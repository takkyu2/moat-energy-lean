module

public import Moat.Rect

/-! # A factorization estimate whose loss is the square root of the index count
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {ψ : Wave (Site L)} {N : ℕ} {u : Repulsion}
    {M : Tag L} {a b m : ℝ} {S T R : Finset (Site L)}

def factored (B : Finset I) (f g : I → Site L → ℝ) (m : ℝ) (k q : Site L) :=
  (∑ i ∈ B, f i k * g i q)/m

def paired (ψ : Wave (Site L)) (M : Tag L) (W : Square L) : Square L :=
  fun k q => W k q * atom ψ M k q

omit [Fintype I] in
theorem factored_rect (ψ : Wave (Site L)) (M : Tag L) (B : Finset I)
    (f g : I → Site L → ℝ) (m : ℝ) (S T : Finset (Site L)) :
    rect (paired ψ M (factored B f g m)) S T =
    (∑ i ∈ B, bill (atom ψ M) (rank (cut S (f i)) (cut T (g i))))/m := by
  simp only [paired,factored,←rect_bill,rect,rank,div_mul_eq_mul_div,sum_mul,←sum_div]
  conv => lhs;arg 1;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]

theorem cut_area (f : Site L → ℝ) (hb : ∀ q ∈ T, |f q| ≤ b) (hb' : 0 ≤ b) :
    area (cut T f) ≤ b^2 * T.card := by
  refine area_bound _ (fun q hq => by simp [cut,hq]) ?_
  intro q
  by_cases hq : q ∈ T
  · simpa [cut,hq] using hb q hq
  · simpa [cut,hq]

theorem cut_bound (ψ : Wave (Site L)) (f : Site L → ℝ)
    (hb : ∀ q ∈ T, |f q| ≤ b) (hb' : 0 ≤ b) :
    mass ψ (cut T f) ≤ b^2 * occ ψ T := by
  refine mass_bound _ _ (fun q hq => by simp [cut,hq]) ?_
  intro q
  by_cases hq : q ∈ T
  · simpa [cut,hq] using hb q hq
  · simpa [cut,hq]

omit [Fintype I] in
theorem aggregate (ψ : Wave (Site L)) (B : Finset I) (f : I → Site L → ℝ)
    (hf : ∀ k ∈ S, ∑ i ∈ B, (f i k)^2 ≤ m*a^2) :
    ∑ i ∈ B, mass ψ (cut S (f i)) ≤ (m*a^2)*occ ψ S := by
  unfold mass
  rw [sum_comm,←sum_subset (subset_univ S) (fun k _ hk => by simp [cut,hk]),occ,mul_sum]
  refine sum_le_sum fun k hk => ?_
  simp only [cut,ite_eq_left hk,←sum_mul]
  exact mul_le_mul_of_nonneg_right (hf k hk) (sq_nonneg _)

theorem bill_bound (h : State u N ψ) (hm : Solo M) (f g : Site L → ℝ)
    (hb : ∀ q ∈ T, |g q| ≤ b) (hb' : 0 ≤ b) :
    (bill (atom ψ M) (rank f (cut T g)))^2 ≤ mass ψ f * (b^2*(2*T.card+(N:ℝ))) := by
  refine (hm.rank_le h.unit f _).trans (mul_le_mul_of_nonneg_left ?_ (mass_nonneg ..))
  have ha := cut_area g hb hb'
  have hg := (cut_bound ψ g hb hb').trans (mul_le_mul_of_nonneg_left (occ_le h T) (sq_nonneg _))
  linarith only [ha,hg]

omit [Fintype I] in
theorem sum_sq (B : Finset I) (x : I → ℝ) :
    (∑ i ∈ B, x i)^2 ≤ (B.card:ℝ) * ∑ i ∈ B, (x i)^2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) x

omit [Fintype I] in
theorem factored_bound (h : State u N ψ) (ht : Solo M) (B : Finset I)
    (f g : I → Site L → ℝ) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ k ∈ S, ∑ i ∈ B, (f i k)^2 ≤ m*a^2)
    (hg : ∀ i ∈ B, ∀ q ∈ T, |g i q| ≤ b) :
    |rect (paired ψ M (factored B f g m)) S T| ≤
      (√(B.card/m)*a*b) * pay ψ N S T := by
  have he := sum_le_sum fun i hi => bill_bound h ht (cut S (f i)) (g i) (hg i hi) hb
  rw [←sum_mul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right (aggregate ψ B f hf) (by positivity))
  have ho := occ_nonneg ψ S
  rw [factored_rect,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  refine le_of_sq_le_sq ?_ (by unfold pay;positivity)
  rw [sq_abs,pay,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact (sum_sq _ _).trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq
    (by field_simp))

theorem paired_congr {W U : Square L} (he : ∀ k ∈ S, ∀ q ∈ T, W k q = U k q) :
    rect (paired ψ M W) S T = rect (paired ψ M U) S T :=
  sum_congr rfl fun k hk => sum_congr rfl fun q hq =>
    congrArg (· * atom ψ M k q) (he k hk q hq)

theorem paired_sym {W : Square L} (h : Symmetric W) (ψ : Wave (Site L)) (M : Tag L) :
    Symmetric (paired ψ M W) := by
  intro k q
  rw [paired,h,atom_comm,paired]

theorem paired_sub (ψ : Wave (Site L)) (M : Tag L) (W U : Square L)
    (S T : Finset (Site L)) :
    rect (paired ψ M (fun k q => W k q - U k q)) S T =
      rect (paired ψ M W) S T - rect (paired ψ M U) S T := by
  simp only [rect,paired,sub_mul,sum_sub_distrib]

theorem Priced.increase {K : Square L} (h : Priced K ψ N R a) (hab : a ≤ b) :
    Priced K ψ N R b :=
  fun S T hs ht => (h S T hs ht).trans (mul_le_mul_of_nonneg_right hab (pay_nonneg ..))

theorem add_three {U V W D : Square L} {c : ℝ}
    (hu : Priced (paired ψ M U) ψ N R a)
    (hv : Priced (paired ψ M V) ψ N R b)
    (hw : Priced (paired ψ M W) ψ N R c)
    (he : ∀ k ∈ R, ∀ q ∈ R, D k q = (U k q+V k q)/2+W k q) :
    Priced (paired ψ M D) ψ N R ((a+b)/2+c) := by
  intro S T hs ht
  have hx := abs_le.mp (hu S T hs ht)
  have hy := abs_le.mp (hv S T hs ht)
  have hz := abs_le.mp (hw S T hs ht)
  rw [paired_congr (fun k hk q hq => he k (hs hk) q (ht hq)),abs_le]
  simp only [rect,paired,add_mul,div_mul_eq_mul_div,sum_add_distrib,←sum_div] at hx hy hz ⊢
  constructor <;> linarith only [hx,hy,hz]

end Spectral
end Moat
