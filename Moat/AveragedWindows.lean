module

public import Moat.SparseWindows

/-! # Exchange-symmetrized window differences under translation averages
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

open Moat.Chords
variable {δ d σ t : ℝ} {ψ : Wave (Site L)} {N : ℕ} {u : Repulsion}
    {M : Family L I J} {Z R : Finset (Site L)} {A B : ℝ}

omit [NeZero L] [Fintype I] [Fintype J] in
theorem average_error {X : Type} {Z : Finset X} (hz : 0 < (Z.card:ℝ))
    (x : ℝ) (g : X → ℝ) : |x - (∑ z ∈ Z, g z)/Z.card| ≤ (∑ z ∈ Z, |x-g z|)/Z.card := by
  rw [show x - (∑ z ∈ Z, g z)/Z.card = (∑ z ∈ Z, (x-g z))/Z.card by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ x hz.ne']]
  rw [abs_div,abs_of_pos hz]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hz.le

omit [NeZero L] in
theorem vector_average {Z : Finset (Site L)} (hz : 0 < (Z.card:ℝ))
    (F : VectorMask L I J) (k q : Site L) (A : ℝ)
    (h : ∀ z ∈ Z, (∑ i, ∑ j, |F i j k q - F i j (k+z) q|) ≤ A) :
    (∑ i, ∑ j, |(F - smear Z F) i j k q|) ≤ A := by
  simp only [Pi.sub_apply,smear_value]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    average_error hz (F i j k q) (fun z => F i j (k+z) q)).trans ?_
  simp only [←sum_div]
  conv => lhs;arg 1; arg 2;ext i;rw [sum_comm]
  rw [sum_comm]
  exact (div_le_iff₀ hz).mpr ((sum_le_card_nsmul _ _ _ h).trans_eq (by
    rw [nsmul_eq_mul,mul_comm]))

theorem interp_avg (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d)
    (hd' : d ≤ δ) (hσ : σ^2 = 1) (hz : 0 < (Z.card:ℝ)) (hx : ∀ z ∈ Z, Tiny t z)
    (k q : Site L) :
    (∑ i, ∑ j, |(interpolation L σ δ d - smear Z (interpolation L σ δ d)) i j k q|) ≤
      800*lip d*t :=
  vector_average hz _ k q _ fun _ h => interp_motion hδ hδ' hd hd' hσ k q (hx _ h)

def drift (Z : Finset (Site L)) (p : I → Site L → ℝ) (i : I) (k : Site L) :=
  p i k - avg Z (p i) k

theorem drift_bound (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (hz : 0 < (Z.card:ℝ)) (hx : ∀ z ∈ Z, Tiny t z) (R : Finset (Site L)) :
    TotalBound (I := Knot δ d) R (drift Z (grid σ)) (40*t/d) := by
  intro k _
  unfold drift avg
  refine (sum_le_sum fun i _ =>
    average_error hz (grid σ i k) (fun z => grid σ i (k+z))).trans ?_
  rw [←sum_div,sum_comm,div_le_iff₀ hz]
  exact (sum_le_card_nsmul _ _ _ (fun z h => grid_motion hδ hd hd' hσ k (hx z h))).trans_eq
    (by rw [nsmul_eq_mul,mul_comm])

def halfSum (U V : VectorMask L I J) : VectorMask L I J :=
  fun i j k q => (U i j k q + V i j k q)/2

theorem Priced.mean {U V : VectorMask L I J} (h : Priced (bundle ψ M U) ψ N R A)
    (h' : Priced (bundle ψ M V) ψ N R B) :
    Priced (bundle ψ M (halfSum U V)) ψ N R ((A+B)/2) := by
  intro S T hs ht
  have he : rect (bundle ψ M (halfSum U V)) S T =
      (rect (bundle ψ M U) S T + rect (bundle ψ M V) S T)/2 := by
    simp only [halfSum,rect,bundle,div_mul_eq_mul_div,add_mul,←sum_div,sum_add_distrib]
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,add_mul]
  exact div_le_div_of_nonneg_right ((abs_add_le ..).trans
    (add_le_add (h _ _ hs ht) (h' _ _ hs ht))) (by norm_num)

def reverseMask (W : VectorMask L I J) : VectorMask L J I := fun j i => W i j

theorem Priced.reverse {W : VectorMask L J I}
    (h : Priced (bundle ψ (fun x j i => M x i j) W) ψ N R A) :
    Priced (bundle ψ M (reverseMask W)) ψ N R A := by
  have he : bundle ψ M (reverseMask W) = bundle ψ (fun x j i => M x i j) W := by
    funext k q
    exact sum_comm
  rwa [he]

omit [NeZero L] in
theorem drift_eq (hz : 0 < (Z.card:ℝ)) (σ δ d : ℝ) :
    gridPair L σ δ d - smear Z (gridPair L σ δ d) =
      halfSum (tensor (drift Z (grid σ)) (grid σ))
        (reverseMask (tensor (drift Z (grid σ)) (grid σ))) := by
  funext i j k q
  simp only [Pi.sub_apply,smear_value,gridPair,pair,halfSum,tensor,reverseMask,drift,avg,rank,grid,
    ←sum_div,sum_add_distrib,←sum_mul,←mul_sum]
  field_simp
  ring

theorem difference_price (hψ : State u N ψ) {M : Family L (Knot δ d) (Knot δ d)} (hm : Free M)
    (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1) (ht : 0 ≤ t)
    (hz : 0 < (Z.card:ℝ)) (hx : ∀ z ∈ Z, Tiny t z) (R : Finset (Site L)) :
    Priced (bundle ψ M (gridPair L σ δ d - smear Z (gridPair L σ δ d))) ψ N R (200*t/d) := by
  have hf := drift_bound hδ hd hd' hσ hz hx R
  have hg : TotalBound (I:=Knot δ d) R (grid σ) 5 := fun k _ => (grid_overlap σ δ hd).2 k
  rw [drift_eq hz]
  exact ((tensor_price hψ hm hf hg (by positivity) (by norm_num)).mean
    (Priced.reverse (tensor_price hψ hm.flip hf hg (by positivity) (by norm_num)))).increase
      (le_of_eq (by ring))

end Spectral
end Moat
