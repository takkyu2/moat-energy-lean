module

public import Moat.VectorProbe
public import Moat.Average

/-! # Transfer all components through one common momentum shift
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {ψ : Wave (Site L)} {N : ℕ} {u : Repulsion} {M : Family L I J}
  {S T R B Z Y : Finset (Site L)} {A : ℝ}

def smear (Z : Finset (Site L)) (W : VectorMask L I J) : VectorMask L I J :=
  fun i j => smooth Z (fun _ _ => 1) (W i j)

def mark (Z : Finset (Site L)) := changeLeg Z (fun _ _ => 1)

omit [NeZero L] in
theorem mark_sq (Z : Finset (Site L)) (k : Site L) (hk : ∀ z ∈ Z, k+z ∈ B) :
    ∑ l ∈ B, (mark Z l k)^2 ≤ Z.card * (1:ℝ)^2 :=
  move_bound Z _ k hk (fun _ _ => by norm_num)

theorem smear_rect (ψ : Wave (Site L)) (M : Family L I J) (W : VectorMask L I J)
    (Z : Finset (Site L)) (hc : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ B) (T : Finset (Site L)) :
    rect (bundle ψ M (smear Z W)) S T =
      (∑ l ∈ B, ∑ i, ∑ j, bill (atom ψ (fun x => M x i j))
        (rank (cut S (mark Z l)) (cut T (W i j l)))) / Z.card := by
  rw [rect_bundle, sum_comm]
  have he (i : I) (j : J) : rect (paired ψ (fun x => M x i j) (smear Z W i j)) S T =
      (∑ l ∈ B, bill (atom ψ (fun x => M x i j))
        (rank (cut S (mark Z l)) (cut T (W i j l)))) / Z.card := by
    unfold smear mark
    rw [paired_congr (fun k hk q _ => move_sum _ _ _ k q (hc _ hk)),factored_rect]
  simp only [he,←sum_div]
  conv => lhs; arg 1;arg 2; ext j;rw [sum_comm]
  rw [sum_comm]
  exact congrArg (· / (Z.card:ℝ)) (sum_congr rfl fun l _ => sum_comm)

theorem smear_bound (h : State u N ψ) (ht : Free M) (hz : 0 < (Z.card:ℝ))
    (ha : 0 ≤ A) (W : VectorMask L I J) (hc : ∀ k ∈ R, ∀ z ∈ Z, k+z ∈ B)
    (he : ∀ l ∈ B, ∀ q ∈ R, (∑ i, ∑ j, |W i j l q|) ≤ A) :
    Priced (bundle ψ M (smear Z W)) ψ N R (√((B.card:ℝ)/Z.card)*A) := by
  intro S T hs ht'
  have hb (l : Site L) (hl : l ∈ B) :=
    vector_probe h ht (cut S (mark Z l)) (fun i j => W i j l) ha
      (T := T) (fun q hq => he _ hl _ (ht' hq))
  have hh := sum_le_sum hb
  rw [←sum_mul] at hh
  have hg := hh.trans (mul_le_mul_of_nonneg_right
    (aggregate ψ B (mark Z) (S := S) (fun k hk => mark_sq Z k (hc k (hs hk)))) (by positivity))
  have ho := occ_nonneg ψ S
  rw [smear_rect _ _ _ _ (fun k hk => hc k (hs hk)),abs_div,abs_of_pos hz,div_le_iff₀ hz]
  refine le_of_sq_le_sq ?_ (by unfold pay;positivity)
  rw [sq_abs,pay,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact (sum_sq _ _).trans ((mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)).trans_eq
    (by field_simp))

omit [NeZero L] [Fintype I] [Fintype J] in
theorem smear_value (Z : Finset (Site L)) (W : VectorMask L I J) (i : I) (j : J) (k q : Site L) :
    smear Z W i j k q = (∑ z ∈ Z, W i j (k+z) q)/Z.card := by
  simp only [smear,smooth,one_mul]

omit [NeZero L] [Fintype I] [Fintype J] in
theorem smear_sub (Z : Finset (Site L)) (U W : VectorMask L I J) :
    smear Z (U-W) = smear Z U - smear Z W := by
  funext i j k q
  simp only [smear_value,Pi.sub_apply,sum_sub_distrib,sub_div]

omit [NeZero L] [Fintype I] [Fintype J] in
theorem smear_comm (Y Z : Finset (Site L)) (U : VectorMask L I J) :
    smear Y (smear Z U) = smear Z (smear Y U) := by
  funext i j k q
  simp only [smear_value,←sum_div]
  rw [sum_comm,div_right_comm]
  simp_rw [add_right_comm k]

omit [NeZero L] [Fintype I] [Fintype J] in
theorem smear_difference (Y Z : Finset (Site L)) (U : VectorMask L I J) :
    smear Y U - smear Z U = smear Y (U - smear Z U) - smear Z (U - smear Y U) := by
  rw [smear_sub,smear_sub,smear_comm Y Z]
  abel

end Spectral
end Moat
