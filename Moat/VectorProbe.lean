module

public import Moat.Factor

/-! # Simultaneous control of a vector of non-orthogonal pair multipliers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

abbrev VectorMask (L : ℕ) (I J : Type) := I → J → Square L

def bundle (ψ : Wave (Site L)) (M : Family L I J) (W : VectorMask L I J) : Square L :=
  fun k q => ∑ i, ∑ j, W i j k q * atom ψ (fun x => M x i j) k q

def stack (M : Family L I J) : Family L Unit (I × J) := fun x _ p => M x p.1 p.2

def aligned (M : Family L I I) := ∀ x i j, M x i j = M x j i
def tensor (p : I → Site L → ℝ) (q : J → Site L → ℝ) : VectorMask L I J :=
  fun i j => rank (p i) (q j)

variable {M : Family L I J} {ψ : Wave (Site L)} {N : ℕ} {u : Repulsion}
    {S T R : Finset (Site L)} {A B : ℝ}

theorem Free.stack (h : Free M) : Free (stack M) := by
  refine ⟨fun x φ => ?_,fun x _ p => h.2 x p.1 p.2⟩
  simpa only [Spectral.stack,Fintype.sum_unique,Fintype.sum_prod_type] using h.1 x φ

theorem rect_bundle (ψ : Wave (Site L)) (M : Family L I J)
    (W : VectorMask L I J) (S T : Finset (Site L)) :
    rect (bundle ψ M W) S T =
      ∑ i, ∑ j, rect (paired ψ (fun x => M x i j) (W i j)) S T := by
  simp only [bundle,rect,paired]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]

theorem rect_bundle_sub (ψ : Wave (Site L)) (M : Family L I J) (W U : VectorMask L I J)
    (S T : Finset (Site L)) :
    rect (bundle ψ M (W - U)) S T =
      rect (bundle ψ M W) S T - rect (bundle ψ M U) S T := by
  simp only [bundle,rect,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem Priced.subtract {W U : VectorMask L I J}
    (h : Priced (bundle ψ M W) ψ N R A) (h' : Priced (bundle ψ M U) ψ N R B) :
    Priced (bundle ψ M (W-U)) ψ N R (A+B) := by
  intro S T hs ht
  rw [rect_bundle_sub,add_mul]
  exact (abs_sub ..).trans (add_le_add (h _ _ hs ht) (h' _ _ hs ht))

theorem Priced.gap {W U V : VectorMask L I J}
    (h : Priced (bundle ψ M (W-U)) ψ N R A) (h' : Priced (bundle ψ M (U-V)) ψ N R B) :
    Priced (bundle ψ M (W-V)) ψ N R (A+B) := by
  intro S T hs ht
  have he := add_le_add (h _ _ hs ht) (h' _ _ hs ht)
  rw [rect_bundle_sub,rect_bundle_sub,←add_mul] at he
  rw [rect_bundle_sub]
  exact (abs_sub_le ..).trans he

def TotalBound (R : Finset (Site L)) (f : I → Site L → ℝ) (A : ℝ) :=
  ∀ k ∈ R, ∑ i, |f i k| ≤ A

variable {f : I → Site L → ℝ} {p : J → Site L → ℝ}

omit [NeZero L] in
theorem TotalBound.point (h : TotalBound R f A) (i : I) (k : Site L) (hk : k ∈ R) :
    |f i k| ≤ A := (single_le_sum (f := fun j => |f j k|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (h _ hk)

omit [NeZero L] in
theorem TotalBound.trim (h : TotalBound R f A) (ha : 0 ≤ A) (hs : S ⊆ R) (k : Site L) :
    ∑ i, |cut S (f i) k| ≤ A := by
  by_cases hk : k ∈ S
  · simpa only [cut,ite_eq_left hk] using h k (hs hk)
  · simpa only [cut,ite_eq_right hk,abs_zero,sum_const_zero] using ha

theorem TotalBound.mass (h : TotalBound R f A) (ha : 0 ≤ A)
    (ψ : Wave (Site L)) (hs : S ⊆ R) :
    ∑ i, Spectral.mass ψ (cut S (f i)) ≤ A^2*occ ψ S := by
  refine sum_mass_le ψ _ (fun i k hk => by simp [cut,hk]) ?_
  intro k
  have he := h.trim ha hs k
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg
    (s := univ) (f := fun i => |cut S (f i) k|) (fun _ _ => abs_nonneg _)

theorem TotalBound.rows (h : TotalBound R f A) (ha : 0 ≤ A) (hs : S ⊆ R) (x : Site L) :
    RowBound (packets (fun i => cut S (f i)) x) (A^2*S.card/volume L) := by
  apply packet_rows
  intro i
  rw [div_mul_cancel₀ _ (volume_pos L).ne']
  refine bounded_sum _ (fun k hk => by simp [cut,hk]) ?_
  intro k
  have he := h.trim ha hs k
  rw [sq]
  refine mul_le_mul ?_ he (by positivity) ha
  exact (single_le_sum (f := fun j => |cut S (f j) k|) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans he

theorem TotalBound.response (h : TotalBound R f A) (ha : 0 ≤ A)
    (hψ : State u N ψ) (hs : S ⊆ R)
    (g : J → Site L → ℝ) {P : Family L J I} (hp : Free P) :
    (tracePair ψ P g (fun i => cut S (f i)))^2 ≤
      (∑ j, Spectral.mass ψ (g j)) * (A^2*(2*S.card+(N:ℝ))) := by
  have hv := volume_pos L
  refine (hp.probe_le hψ.unit g _ (by positivity) (h.rows ha hs)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => Spectral.mass_nonneg ..)
  have he := (h.mass ha ψ hs).trans (mul_le_mul_of_nonneg_left (occ_le hψ _) (sq_nonneg _))
  rw [mul_assoc 2,div_mul_cancel₀ _ hv.ne']
  linarith only [he]

theorem tensor_price (hψ : State u N ψ) (hm : Free M)
    (hf : TotalBound R f A) (hp : TotalBound R p B) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Priced (bundle ψ M (tensor f p)) ψ N R (A*B) := by
  intro S T hs ht
  change |rect (model ψ M f p) S T| ≤ _
  rw [model_rect]
  have he := hp.response hb hψ ht (fun i => cut S (f i)) hm
  have hx := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by unfold pay;positivity)
  rw [sq_abs,pay,mul_pow,mul_pow,sq_sqrt (by positivity)]
  exact he.trans ((mul_le_mul_of_nonneg_right (hf.mass ha ψ hs) (by positivity)).trans_eq (by ring))

theorem vector_probe (hψ : State u N ψ) (hm : Free M)
    (F : Site L → ℝ) (G : I → J → Site L → ℝ) (ha : 0 ≤ A)
    (he : ∀ k ∈ T, ∑ i, ∑ j, |G i j k| ≤ A) :
    (∑ i, ∑ j, bill (atom ψ (fun x => M x i j)) (rank F (cut T (G i j))))^2 ≤
      mass ψ F * (A^2*(2*T.card+(N:ℝ))) := by
  have hh : TotalBound T (fun p : I × J => G p.1 p.2) A := by
    intro k hk
    rw [Fintype.sum_prod_type]
    exact he k hk
  simpa only [tracePair,Fintype.sum_unique,Fintype.sum_prod_type,stack] using
    hh.response ha hψ (subset_refl T) (fun _ => F) hm.stack

end Spectral
end Moat
