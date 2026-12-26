module

public import Moat.TubeGrid

/-! # Column bound off the two vertical singularities of the inverse weight
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Tube
open Moat.Contour
variable {B : ℕ} [NeZero B] {i j : ZMod B}
    {e : Arc} {z u v x y t β δ K r a b w M : ℝ}

open Atlas
variable {τ : ℝ}

theorem separation (hd : 0 < δ) {c : ℝ}
    (hx : |sin (angle i)| ≥ δ) (hy : |sin (angle j)| ≥ δ)
    (hx' : |cos (angle i)-c| ≤ a) (hy' : |cos (angle j)-c| ≤ a)
    (he : angle i ≤ π ↔ angle j ≤ π) :
    (i.val : ℝ) - j.val ≤ a/δ * B := by
  have hi := angle_bounds i
  have hj := angle_bounds j
  have hh (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 2*π) (h : ¬ t ≤ π) : sin t ≤ 0 := by
    rw [←sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)
  have hv : 2*δ ≤ |sin (angle i)+sin (angle j)| ∧
      |(angle i-angle j)/2| ≤ π/2 := by
    by_cases h : angle i ≤ π
    · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hi.1 h)] at hx
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hj.1 (he.mp h))] at hy
      exact ⟨le_trans (by linarith) (le_abs_self _),
        abs_le.mpr ⟨by linarith [hi.1,he.mp h],by linarith [hj.1]⟩⟩
    · have h' := mt he.mpr h
      rw [abs_of_nonpos (hh _ hi h)] at hx
      rw [abs_of_nonpos (hh _ hj h')] at hy
      exact ⟨le_trans (by linarith) (neg_le_abs _),
        abs_le.mpr ⟨by linarith [hj.2],by linarith [hi.2]⟩⟩
  have hs : 2*δ ≤ |2 * sin ((angle i+angle j)/2)| := by
    rw [sin_add_sin,abs_mul] at hv
    exact hv.1.trans (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have hz := mul_abs_le_abs_sin hv.2
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hz
  have hc : |cos (angle i) - cos (angle j)| ≤ 2*a := by
    rw [abs_le] at hx' hy' ⊢
    constructor <;> linarith
  rw [cos_sub_cos,abs_mul,neg_mul,abs_neg] at hc
  have hk := (mul_le_mul hs hz (by positivity) (abs_nonneg _)).trans hc
  have hm := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (le_abs_self (angle i-angle j)) (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 2/π))
  have hw := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*δ)).trans hk
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  unfold angle at hw
  field_simp at hw ⊢
  linarith only [hw,mul_nonneg hb.le ((abs_nonneg _).trans hx')]

def relevant (δ a : ℝ) (i : ZMod B) :=
  univ.filter fun j : ZMod B => Scatter.Low δ a (i,j)

theorem count (hB : 2 ∣ B) (hd : 0 < δ) (ha : 0 ≤ a) (i : ZMod B) :
    ((relevant δ a i).card : ℝ) ≤ 2*(a/δ * B+1) := by
  let P := fun j : ZMod B => angle j ≤ π
  let S := relevant δ a i
  have h (A : Finset (ZMod B)) (hA : A ⊆ S)
      (he : ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y) :
      (A.card : ℝ) ≤ a/δ * B + 1 := by
    apply val_card_bound A (by positivity)
    have hm (j : ZMod B) (hj : j ∈ A) :
        δ ≤ |sin (angle j)| ∧ |cos (angle j)-(1-cos (angle i))| ≤ a := by
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp (hA hj)).2
      change δ ≤ |sin (node j)| at h₁
      rw [(trig hB j).2] at h₁
      rw [show cos (angle j)-(1-cos (angle i)) = Duet.band (i,j) by
        unfold Duet.band g momentum;dsimp;ring]
      exact ⟨h₁,h₂⟩
    exact fun x hx y hy => separation hd (hm x hx).1 (hm y hy).1
      (hm x hx).2 (hm y hy).2 (he x hx y hy)
  have hl := h (S.filter P) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hr := h (S.filter fun x => ¬ P x) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  change (S.card : ℝ) ≤ _
  rw [←card_filter_add_card_filter_not P,Nat.cast_add]
  linarith

def colWidth (δ M : ℝ) := 2*(M/δ+1)*Scatter.ceiling δ

theorem colWidth_pos (hd : 0 < δ) (hm : 0 < M) : 0 < colWidth δ M := by
  have := Scatter.ceiling_pos hd
  unfold colWidth
  positivity

namespace Frame
variable (s : Frame B β K r τ M w)
include s

theorem col (i : ZMod B) :
    (∑ j, Scatter.weight (margin β) (M*w) w (i,j)) ≤ colWidth (margin β) M * (B*w) := by
  let S := relevant (margin β) (M*w) i
  have he : ∑ j, Scatter.weight (margin β) (M*w) w (i,j) =
      ∑ j ∈ S, Scatter.weight (margin β) (M*w) w (i,j) := by
    refine (sum_subset (subset_univ _) (fun j _ hj => ?_)).symm
    exact not_ne_iff.mp fun h => hj (mem_filter.mpr ⟨mem_univ _,Scatter.support h⟩)
  rw [he]
  refine (sum_le_sum fun j _ => Scatter.capped s.pos (M*w) s.thickness (i,j)).trans ?_
  rw [sum_const,nsmul_eq_mul,colWidth,mul_right_comm _ (Scatter.ceiling _) _]
  refine mul_le_mul_of_nonneg_right ((count s.box s.pos
    (mul_nonneg s.mpos.le s.thickness.le) i).trans ?_) (Scatter.ceiling_pos s.pos).le
  have hb : 1 ≤ B*w := by
    have hh := mul_le_mul_of_nonneg_right s.mesh (Nat.cast_nonneg (α := ℝ) B)
    rw [width] at hh
    linarith only [hh,two_le_pi]
  simp only [div_eq_mul_inv]
  linarith only [hb]

theorem column {I : ℝ} (ho : 0 < I) (i : ZMod B) :
    (∑ j, Scatter.weight (margin β) (M*w) w (i,j)) ≤
      colWidth (margin β) M/I/B * (volume B * (w*I)) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  refine (s.col i).trans_eq ?_
  unfold volume
  field_simp

end Frame

end Tube
end Moat
