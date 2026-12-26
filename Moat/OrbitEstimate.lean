module

public import Moat.OrbitHigh
public import Moat.OrbitIntegral
public import Moat.OrbitNormal

/-! # High kinetic channel with a single finite-volume remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}

variable {K : Type} [Fintype K] {m n : K → Site L → ℝ} {c : K → ℝ}

variable {W : K → K → ℝ}

open Chords
variable {R : ℝ}


variable {h : K → Site L → ℝ}

theorem estimate (hr : 1 < r) (hcmt : High δ r T)
    (hz : 0 < (Z.card:ℝ)) (hs : ∀ z ∈ Z, gap z 0 ≤ δ)
    (hd : 0 < d) (hd' : d ≤ 1/20) (hh : ∀ i k, |h i k| ≤ 1)
    (he : ∀ i, m i = Trio.band d (h i))
    (hδ : 0 < δ) (hc : ∀ i, 0 < c i) (hR : ∀ i, δ ≤ R*c i)
    (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (ha : ∀ i k, m i k ≠ 0 → δ ≤ height k)
    (hg : ∀ i k, m i k ≠ 0 → height k ≤ R*c i)
    (hb : ∀ i j, |W i j| ≤ 1)
    (hl : ∀ i j k, W i j ≠ 0 → m j k ≠ 0 → height k ≤ R*c i)
    (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (hA : 0 ≤ A)
    (hp : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (hM : 0 ≤ M)
    (hi : ∀ P, U P ≠ 0 → pairSum δ P ≤ D) (hD : 0 ≤ D)
    (hw : ∀ i j, W i j = W j i)
    (ha' : 0 < a) (he' : ∀ i k, m i k ≠ 0 → δ^2 + height k^2 ≤ a*c i^2)
    (ψ : Wave (Site L)) :
    (test r (smooth Z U) T (cover W m) ψ)^2 ≤
      (2*r*a * fuel δ r (smooth Z U) T ψ +
        Fintype.card K * overhead Z d δ R D A M ψ) * debit m c ψ := by
  have hv := volume_pos L
  rw [←value hw hc]
  refine (charge hr hm ..).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hm _ _) (by positivity)))
  have hr' := zero_lt_one.trans hr
  have hm' (i : K) (q : Site L) (hq : take W c m i q ≠ 0) : δ ≤ height q :=
    (take_range ha hl hq).1
  simp only [high_price hr hcmt _ (hm' _),add_div,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [←sum_div,←mul_sum]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integrated hw hb hc hm ht ha' hδ he' r _ _ ψ) hr'.le) hv.le).trans_eq ?_
    field_simp
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) fun i _ =>
        normal hr hz hs hd hd' hh he hδ hc hR hm ht ha hg hb hl hu hA hp hM hi hD i ψ

end Orbit
end Moat
