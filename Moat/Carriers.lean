module

public import Moat.ShapeNorm

/-! # A period-four real carrier annihilated by the stencil
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def sign4 (j : ZMod 4) : ℂ := if j = 0 ∨ j = 1 then 1 else -1

theorem sign4_flip (j : ZMod 4) : sign4 (j+1) = -sign4 (j-1) := by
  have h : ∀ k : ZMod 4, (k+1=0 ∨ k+1=1) ↔ ¬ (k-1=0 ∨ k-1=1) := by decide
  unfold sign4
  by_cases e : j - 1 = 0 ∨ j - 1 = 1 <;> simp only [h,e] <;> simp

omit [NeZero L] in
theorem carrier (h : 4 ∣ L) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : Site L → ℂ, (∀ x, ‖m x‖ = t) ∧ (∀ x, m x ^ 2 = (t:ℂ)^2) ∧
      (∀ x, m (x + ex L) = -m (x - ex L)) ∧ ∀ x, stencil m x = 0 := by
  let σ := ZMod.castHom h (ZMod 4)
  let m : Site L → ℂ := fun x => sign4 (σ x.1) * t
  have hf (x : Site L) : m (x + ex L) = -m (x - ex L) := by
    simp [m,ex,sign4_flip]
  refine ⟨m,?_,?_,hf,?_⟩
  · intro x
    have h1 (j : ZMod 4) : ‖sign4 j‖ = 1 := by unfold sign4; split <;> simp
    simp [m,h1,abs_of_nonneg ht]
  · intro x
    have h1 (j : ZMod 4) : sign4 j ^ 2 = 1 := by unfold sign4; split <;> norm_num
    simp only [m,mul_pow,h1,one_mul]
  · intro x
    have hp : m (x + ey L) = m x := by simp [m,ey]
    have hn : m (x - ey L) = m x := by simp [m,ey]
    rw [stencil,hf,hp,hn,smul_eq_mul]
    ring

/-- Add both translates by one lattice spacing. -/
def axial (f : Site L → ℂ) (x : Site L) := f (x + ex L) + f (x - ex L)

omit [NeZero L] in
theorem axial_even {f : Site L → ℂ} (h : ∀ x, f (-x) = f x) (x : Site L) :
    axial f (-x) = axial f x := by
  rw [axial,axial,show -x + ex L = -(x-ex L) by abel,
    show -x - ex L = -(x+ex L) by abel,h,h,add_comm]

omit [NeZero L] in
theorem axial_zero {f : Site L → ℂ} (h : ∀ x, f (-x) = f x) :
    axial f 0 = 2 * f (ex L) := by rw [axial,zero_add,zero_sub,h,two_mul]

theorem axial_orth (f : Site L → ℂ) {m : Site L → ℂ}
    (hm : ∀ x, m (x + ex L) = -m (x - ex L)) (i : Site L) :
    ∑ j, conj (axial f (i-j)) * m j = 0 := by
  have e (d : Site L) : ∑ j, conj (f (i-j+d)) * m j = ∑ j, conj (f (i-j)) * m (j+d) := by
    refine Fintype.sum_equiv (Equiv.addRight (-d)) _ _ fun j => ?_
    change _ = conj (f (i - (j + -d))) * m (j + -d + d)
    rw [show i-(j + -d) = i-j+d by abel,neg_add_cancel_right]
  simp only [axial,sub_eq_add_neg (i - _) (ex L),map_add,add_mul,sum_add_distrib,e,hm]
  simp [sub_eq_add_neg]

omit [NeZero L] in
theorem stencil_shift (f : Site L → ℂ) (d x : Site L) :
    stencil (fun y => f (y+d)) x = stencil f (x+d) := by
  simp only [stencil,sub_eq_add_neg,add_right_comm x d]

omit [NeZero L] in
theorem stencil_axial (f : Site L → ℂ) :
    stencil (axial f) = axial (stencil f) := by
  funext x
  unfold axial
  simp only [sub_eq_add_neg,stencil_add,stencil_shift]

theorem axial_rms (f : Site L → ℂ) : rms (axial f) ≤ 2 * rms f := by
  rw [two_mul]
  exact (rms_add _ _).trans_eq (congrArg₂ (· + ·)
    (rms_equiv f (Equiv.addRight (ex L))) (rms_equiv f (Equiv.subRight (ex L))))

theorem axial_size (f : Site L → ℂ) : size (axial f) ≤ 2 * size f := by
  rw [two_mul]
  exact (size_add _ _).trans_eq (congrArg₂ (· + ·)
    (size_equiv f (Equiv.addRight (ex L))) (size_equiv f (Equiv.subRight (ex L))))

def corr (z : ℂ) (f : Site L → ℂ) (i j : Site L) := z * axial f (i-j)

omit [NeZero L] in
theorem corr_symm (z : ℂ) {f : Site L → ℂ} (h : ∀ x, f (-x) = f x) (i j : Site L) :
    corr z f i j = corr z f j i := by
  rw [corr,corr,←neg_sub j i,axial_even h]

theorem corr_orth (z : ℂ) (f : Site L → ℂ) {m : Site L → ℂ}
    (hm : ∀ x, m (x + ex L) = -m (x - ex L)) (i : Site L) :
    ∑ j, conj (corr z f i j) * m j = 0 := by
  simp only [corr,map_mul,mul_assoc,←mul_sum,axial_orth f hm i,mul_zero]

omit [NeZero L] in
theorem stencil_corr (z : ℂ) (f : Site L → ℂ) :
    stencil (corr z f) = corr z (stencil f) := by
  funext i j
  have he := stencil_shift (axial f) (-j) i
  rw [stencil_axial] at he
  simp only [stencil,smul_eq_mul] at he
  simp only [stencil,corr,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
    sub_eq_add_neg i j,sub_eq_add_neg _ j]
  rw [←he]
  ring

theorem corr_rms (z : ℂ) (f : Site L → ℂ) (i : Site L) :
    rms (corr z f i) ≤ ‖z‖ * (2 * rms f) := by
  change rms (z • (fun j => axial f ((Equiv.subLeft i) j))) ≤ _
  rw [rms_smul,rms_equiv]
  exact mul_le_mul_of_nonneg_left (axial_rms _) (norm_nonneg _)

theorem corr_size (z : ℂ) (f : Site L → ℂ) (i : Site L) :
    size (corr z f i) ≤ ‖z‖ * (2 * size f) := by
  change size (z • (fun j => axial f ((Equiv.subLeft i) j))) ≤ _
  rw [size_smul,size_equiv]
  exact mul_le_mul_of_nonneg_left (axial_size _) (norm_nonneg _)

end HC
end Moat
