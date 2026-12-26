module

public import Moat.Sample

/-! # Rectangular estimates for momentum kernels and annular differences
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

abbrev Square (L : ℕ) := Site L → Site L → ℝ
def rect (K : Square L) (S T : Finset (Site L)) := ∑ k ∈ S, ∑ q ∈ T, K k q
def Symmetric (K : Square L) : Prop := ∀ k q, K k q = K q k
def pay (ψ : Wave (Site L)) (N : ℕ) (S T : Finset (Site L)) :=
  √(occ ψ S * (2*(T.card:ℝ) + N))
def Priced (K : Square L) (ψ : Wave (Site L)) (N : ℕ) (R : Finset (Site L)) (c : ℝ) :=
  ∀ S T, S ⊆ R → T ⊆ R → |rect K S T| ≤ c * pay ψ N S T
def cut (S : Finset (Site L)) (f : Site L → ℝ) (k : Site L) := if k ∈ S then f k else 0

variable {K : Square L} {S T R : Finset (Site L)}
variable {ψ : Wave (Site L)} {N : ℕ} {A : ℝ}

omit [NeZero L] in
theorem Symmetric.transpose (h : Symmetric K) (S T : Finset (Site L)) :
    rect K S T = rect K T S := by
  rw [rect,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _

omit [NeZero L] in
theorem rect_diff (K : Square L) (h : S ⊆ T) :
    rect K T T - rect K S S = rect K (T \ S) T + rect K S (T \ S) := by
  have he : rect K S (T \ S) + rect K S S = rect K S T := by
    unfold rect
    rw [←sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_sdiff h
  have hf : rect K (T \ S) T + rect K S T = rect K T T := sum_sdiff h
  rw [←hf,←he]
  ring

theorem Priced.change (h : Priced K ψ N R A) (hk : Symmetric K) (hs : S ⊆ T) (ht : T ⊆ R) :
    |rect K T T - rect K S S| ≤
      A * pay ψ N (T \ S) T + A * pay ψ N (T \ S) S := by
  rw [rect_diff K hs,hk.transpose S]
  have he : T \ S ⊆ R := Subset.trans sdiff_subset ht
  exact (abs_add_le ..).trans (add_le_add (h _ _ he ht) (h _ _ he (hs.trans ht)))

theorem pay_nonneg (ψ : Wave (Site L)) (N : ℕ) (S T : Finset (Site L)) :
    0 ≤ pay ψ N S T := sqrt_nonneg _

theorem pay_le (ψ : Wave (Site L)) (N : ℕ) (S T : Finset (Site L))
    {P Q : ℝ} (hp : occ ψ S ≤ P) (hq : 2*(T.card:ℝ)+N ≤ Q) : pay ψ N S T ≤ √(P*Q) :=
  sqrt_le_sqrt (mul_le_mul hp hq (by positivity) ((occ_nonneg ..).trans hp))

theorem rect_bill (K : Square L) (S T : Finset (Site L)) (f g : Site L → ℝ) :
    rect (fun k q => rank f g k q * K k q) S T = bill K (rank (cut S f) (cut T g)) := by
  rw [rect,bill,←sum_subset (subset_univ S) (f := fun k => ∑ q, rank (cut S f) (cut T g) k q * K k q)
    (fun k _ hk => by simp [rank,cut,hk])]
  refine sum_congr rfl fun k hk => ?_
  simp only [rank,cut,ite_eq_left hk,mul_ite,ite_mul,mul_zero,zero_mul,←sum_filter,
    filter_mem_eq_inter,univ_inter]

def model (ψ : Wave (Site L)) (T : Family L I J) (f : I → Site L → ℝ) (g : J → Site L → ℝ) :
    Square L := fun k q =>
  ∑ i, ∑ j, rank (f i) (g j) k q * atom ψ (fun x => T x i j) k q

theorem model_rect (ψ : Wave (Site L)) (M : Family L I J)
    (f : I → Site L → ℝ) (g : J → Site L → ℝ) (S T : Finset (Site L)) :
    rect (model ψ M f g) S T =
      tracePair ψ M (fun i => cut S (f i)) (fun j => cut T (g j)) := by
  simp only [rect,model,tracePair,←rect_bill]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]

theorem sample_sym (ψ : Wave (Site L)) (f p : I → Site L → ℝ) {d : ℝ} (hd : 0 < d) :
    Symmetric (model ψ (sample f hd) p p) := by
  intro k q
  unfold model
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have he : (fun x => sample f hd x i j) = (fun x => sample f hd x j i) := by
    funext x
    apply LinearMap.ext
    intro φ
    exact LocalTest.commute _ _ _ _
  rw [he,atom_comm _ _ k q,rank,rank,mul_comm (p i k)]

def Overlap (f : I → Site L → ℝ) (A : ℝ) : Prop :=
  (∀ i k, |f i k| ≤ 1) ∧ ∀ k, ∑ i, |f i k| ≤ A

omit [NeZero L] in
theorem Overlap.restrict {f : I → Site L → ℝ} (h : Overlap f A) (S : Finset (Site L)) :
    Overlap (fun i => cut S (f i)) A := by
  constructor
  · intro i k
    simp only [cut]
    split
    · exact h.1 i k
    · norm_num
  · intro k
    refine le_trans (sum_le_sum (g := fun i => |f i k|) ?_) (h.2 k)
    intro i _
    simp only [cut]
    split
    · exact le_rfl
    · simp only [abs_zero,abs_nonneg]

omit [NeZero L] in
theorem Overlap.squares {f : I → Site L → ℝ} (h : Overlap f A) (k : Site L) :
    ∑ i, (f i k)^2 ≤ A := by
  refine (sum_le_sum (s := univ) (fun i _ => ?_)).trans (h.2 k)
  rw [←sq_abs,sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.1 _ _)

theorem Overlap.row {f : I → Site L → ℝ} (h : Overlap f A)
    {B : ℝ} (hs : ∀ i, ∑ k, |f i k| ≤ B) (hA : 0 ≤ A) (x : Site L) :
    RowBound (packets f x) (A*B / volume L) := by
  apply packet_rows
  intro i
  rw [div_mul_cancel₀ _ (volume_pos L).ne',mul_comm A]
  refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h.2 k) (abs_nonneg (f i k)))).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (hs i) hA

theorem Overlap.cut_mass {f : I → Site L → ℝ} (h : Overlap f A)
    (ψ : Wave (Site L)) (S : Finset (Site L)) :
    ∑ i, mass ψ (cut S (f i)) ≤ A * occ ψ S :=
  sum_mass_le ψ _ (fun i k hk => by simp [cut,hk]) (h.restrict S).squares

theorem Overlap.cut_row {f : I → Site L → ℝ} (h : Overlap f A) (hA : 0 ≤ A)
    (S : Finset (Site L)) (x : Site L) :
    RowBound (packets (fun i => cut S (f i)) x) (A * S.card / volume L) := by
  apply (h.restrict S).row _ hA
  intro i
  simpa only [one_mul] using bounded_sum (fun k => |cut S (f i) k|) (S := S)
    (fun k hk => by simp [cut,hk]) ((h.restrict S).1 i)

theorem model_price {u : Repulsion} (h : State u N ψ) {M : Family L I J} (hm : Free M)
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    (hf : Overlap f A) (hg : Overlap g A) (hA : 0 ≤ A) (R : Finset (Site L)) :
    Priced (model ψ M f g) ψ N R A := by
  intro S T _ _
  rw [model_rect]
  have hp := volume_pos L
  have he := hm.probe_le h.unit (fun i => cut S (f i)) _ (by positivity) (hg.cut_row hA T)
  have ht := (hg.cut_mass ψ T).trans (mul_le_mul_of_nonneg_left (occ_le h T) hA)
  have ha := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (mul_nonneg hA (pay_nonneg ..))
  rw [sq_abs,pay,mul_pow,sq_sqrt (by positivity),tracePair]
  refine he.trans ((mul_le_mul (hf.cut_mass ψ S) (add_le_add le_rfl ht)
    (add_nonneg (by positivity) (sum_nonneg fun _ _ => mass_nonneg ..))
    (by positivity)).trans_eq ?_)
  rw [mul_assoc 2,div_mul_cancel₀ _ hp.ne']
  ring

end Spectral
end Moat
