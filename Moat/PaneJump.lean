module

public import Moat.PaneGrid

/-! # First and mixed differences of the rectangular smoothing kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Pane
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


def times (Z : Finset (Site L)) (v : Site L) := Z.image (fun x => x-v)

omit [NeZero L] in
theorem mem_times : z ∈ times Z v ↔ z+v ∈ Z := by
  constructor
  · intro hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    rwa [sub_add_cancel]
  exact fun h => mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

omit [NeZero L] in
theorem times_card (Z : Finset (Site L)) (v : Site L) : (times Z v).card = Z.card :=
  card_image_of_injective _ (show Function.Injective (fun x : Site L => x-v) from
    fun _ _ h => sub_left_inj.mp h)

omit [NeZero L] in
theorem shifted (Z : Finset (Site L)) (v : Site L) (f : Site L → ℝ) :
    (∑ x ∈ times Z v, f x) = ∑ x ∈ Z, f (x-v) := by
  exact sum_image (show Function.Injective (fun x : Site L => x-v) from
    fun _ _ h => sub_left_inj.mp h).injOn

omit [NeZero L] in
theorem lost (he : Y.card = Z.card) (hf : ∀ x, |f x| ≤ A) :
    |(∑ x ∈ Y, f x) - ∑ x ∈ Z, f x| ≤ 2*(Z \ Y).card * A := by
  have hh (S : Finset (Site L)) : |∑ x ∈ S, f x| ≤ S.card * A :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => hf x)).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  have hc : (Y \ (Y ∩ Z)).card = (Z \ Y).card ∧ (Z \ (Y ∩ Z)).card = (Z \ Y).card := by
    have hm := card_sdiff_add_card_inter Z Y
    rw [inter_comm Z Y] at hm
    rw [card_sdiff_of_subset inter_subset_left,card_sdiff_of_subset inter_subset_right]
    omega
  rw [←sum_sdiff (inter_subset_left (s₁:=Y) (s₂:=Z)),
    ←sum_sdiff (inter_subset_right (s₁:=Y) (s₂:=Z)),add_sub_add_right_eq_sub]
  refine (abs_sub ..).trans ((add_le_add (hh _) (hh _)).trans_eq ?_)
  rw [hc.1,hc.2,two_mul,add_mul]

def Jump (Z : Finset (Site L)) (v : Site L) (B : ℝ) :=
  2*(Z \ times Z v).card ≤ B*Z.card

omit [NeZero L] in
theorem Jump.diff (hz : 0 < (Z.card:ℝ)) (hA : 0 ≤ A) (h : Jump Z v B)
    (hf : ∀ x, |f x| ≤ A) (k : Site L) :
    |Cloud.avg Z f (k+v)-Cloud.avg Z f k| ≤ B*A := by
  rw [Cloud.avg,Cloud.avg,←sub_div,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  have he := lost (times_card Z v) (f:=fun x => f (k-x)) (fun x => hf _)
  rw [shifted] at he
  simp_rw [show ∀ x, k-(x-v) = k+v-x by intro x;abel] at he
  exact he.trans ((mul_le_mul_of_nonneg_right h hA).trans_eq (by ring))

omit [NeZero L] in
theorem avg_commute (Z : Finset (Site L)) (v : Site L) (f : Site L → ℝ) (k : Site L) :
    Cloud.avg Z f (k+v)-Cloud.avg Z f k =
      Cloud.avg Z (fun x => f (x+v)-f x) k := by
  simp only [Cloud.avg,add_sub_right_comm k v,sum_sub_distrib,sub_div]

omit [NeZero L] in
theorem Jump.twice (hz : 0 < (Z.card:ℝ)) (hb : 0 ≤ B) (hx : Jump Z v B) (hy : Jump Z z B)
    (hf : ∀ x, |f x| ≤ 1) (k : Site L) :
    |Cloud.avg Z (Cloud.avg Z f) (k+v+z)-Cloud.avg Z (Cloud.avg Z f) (k+v) -
    (Cloud.avg Z (Cloud.avg Z f) (k+z)-Cloud.avg Z (Cloud.avg Z f) k)| ≤ B^2 := by
  rw [avg_commute,avg_commute Z z _ k,sq]
  exact hx.diff hz hb (fun x => (hy.diff hz zero_le_one hf x).trans_eq (mul_one _)) k

end Pane
end Moat
