module

public import Moat.WeaveChoose
public import Moat.Radial
public import Moat.ChordData
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Lower quadrature bounds on a periodic grid by one-dimensional substitution
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Atlas
variable {B : ℕ} [NeZero B] {i j : ZMod B} {x y a b c d t u v w : ℝ}

def step (B : ℕ) : ℝ := 2*π/B

def center (B : ℕ) : ZMod B := (B/2 : ℕ)

def node (i : ZMod B) := step B * (i+center B).val - π

theorem step_pos (B : ℕ) [NeZero B] : 0 < step B := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  unfold step
  positivity

theorem width (B : ℕ) [NeZero B] : step B * B = 2*π :=
  div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne B)

def cell (i : ZMod B) := Set.Ico (node i) (node i + step B)

theorem cover (B : ℕ) [NeZero B] (hx : x ∈ Set.Ico (-π) π) : ∃ i : ZMod B, x ∈ cell i := by
  have hp := step_pos B
  let j := ⌊(x+π)/step B⌋₊
  have hn : 0 ≤ (x+π)/step B := div_nonneg (by linarith [hx.1]) hp.le
  have hj : j < B := by
    dsimp [j]
    rw [Nat.floor_lt hn,div_lt_iff₀ hp,mul_comm,width]
    linarith [hx.2]
  have hu := (le_div_iff₀ hp).mp (Nat.floor_le hn)
  have hv := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((x+π)/step B))
  refine ⟨(j:ZMod B) - center B,?_⟩
  rw [cell,Set.mem_Ico,node,sub_add_cancel,ZMod.val_natCast,Nat.mod_eq_of_lt hj]
  dsimp [j]
  constructor <;> linarith

def stepFn (v : ZMod B → ℝ) (x : ℝ) :=
  ∑ i, (cell i).indicator (fun _ => v i) x

omit [NeZero B] in
theorem step_int (v : ZMod B → ℝ) (i : ZMod B) :
    Integrable ((cell i).indicator (fun _ => v i)) :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico];exact ENNReal.ofReal_ne_top))

theorem step_sum (v : ZMod B → ℝ) :
    ∫ x, stepFn v x = step B * ∑ i, v i := by
  unfold stepFn
  rw [integral_finsetSum _ (fun i _ => step_int v i),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [cell,integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico,
    add_sub_cancel_left,max_eq_left (step_pos B).le,smul_eq_mul]

theorem step_nonneg {v : ZMod B → ℝ} (hv : ∀ i, 0 ≤ v i) (x : ℝ) :
    0 ≤ stepFn v x :=
  sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hv i) x

theorem step_bound {v : ZMod B → ℝ} (hv : ∀ i, 0 ≤ v i) (hx : x ∈ cell i) :
    v i ≤ stepFn v x := by
  have he := single_le_sum (s := univ) (f := fun j => (cell j).indicator (fun _ => v j) x)
    (fun j _ => Set.indicator_nonneg (fun _ _ => hv j) x) (mem_univ i)
  rw [Set.indicator_of_mem hx] at he
  exact he

theorem compare {s : Set ℝ} {F φ φ' : ℝ → ℝ} {v : ZMod B → ℝ}
    (hs : MeasurableSet s) (hF : IntegrableOn F s)
    (hd : ∀ x ∈ s, HasDerivAt φ (φ' x) x) (hi : Set.InjOn φ s)
    (hr : ∀ x ∈ s, φ x ∈ Set.Ico (-π) π)
    (hv : ∀ i, 0 ≤ v i)
    (he : ∀ x ∈ s, ∀ i, |node i - φ x| ≤ step B → F x ≤ |φ' x| * v i) :
    ∫ x in s, F x ≤ step B * ∑ i, v i := by
  have hu : Integrable (stepFn v) := integrable_finsetSum _ (fun i _ => step_int v i)
  have hd' (x) (hx : x ∈ s) := (hd x hx).hasDerivWithinAt (s := s)
  have hw := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd' hi (stepFn v)).mp
    hu.integrableOn
  have hc : ∫ x in φ '' s, stepFn v x ≤ ∫ x, stepFn v x :=
    setIntegral_le_integral hu (Eventually.of_forall (step_nonneg hv))
  rw [integral_image_eq_integral_abs_deriv_smul hs hd' hi,step_sum] at hc
  refine le_trans (setIntegral_mono_on hF hw hs fun x hx => ?_) hc
  obtain ⟨i,hy⟩ := cover B (hr x hx)
  refine (he x hx i ?_).trans (mul_le_mul_of_nonneg_left (step_bound hv hy) (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1,step_pos B]⟩

theorem affine {s : Set ℝ} {F : ℝ → ℝ} {v : ZMod B → ℝ}
    (hs : MeasurableSet s) (hF : IntegrableOn F s) (hb : b ≠ 0)
    (hr : ∀ x ∈ s, a+b*x ∈ Set.Ico (-π) π)
    (hv : ∀ i, 0 ≤ v i)
    (he : ∀ x ∈ s, ∀ i, |node i - (a+b*x)| ≤ step B → F x ≤ v i) :
    |b| * (∫ x in s, F x) ≤ step B * ∑ i, v i := by
  rw [←integral_const_mul]
  refine compare (φ := fun x => a+b*x) (φ' := fun _ => b) hs (hF.const_mul _)
    ?_ ?_ hr hv (fun x hx i hi => mul_le_mul_of_nonneg_left (he x hx i hi) (abs_nonneg _))
  · intro x _
    simpa using (((hasDerivAt_id' x).const_mul b).const_add a)
  · exact fun _ _ _ _ h => mul_left_cancel₀ hb (add_left_cancel h)

end Atlas
end Moat
