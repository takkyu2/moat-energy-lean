module

public import Moat.SieveTest

/-! # Low radial channel for a general momentum filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Sieve
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}

open Moat.Cloud
variable {Z : Finset (Site L)}


variable {σ : Site L → ℝ}

variable {μ : Site L → ℝ}

def near (σ : Site L → ℝ) (r : ℝ) (μ e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :=
  ∑ i, bill (Spectral.atom ψ (tag r (A i)))
    (fun k q => σ (k+q) * (Ray.weighted μ e (H i) k * f q))

omit [Nonempty I] in
theorem near_eq (σ : Site L → ℝ) (r : ℝ) (μ e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    near σ r μ e f H A ψ = Ray.work r μ e f H (fun i => filterTest σ (A i)) ψ := by
  simp only [near,Ray.work,filter_tag,bill,Sieve.atom,rank]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem first_near (hz : Bounded σ) (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (ht : ∀ i x, idle r (A i x)) (hb : ∀ i x w, ‖A i x w‖ ≤ b*‖w‖)
    (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (e : Site L → ℝ) (H : J → Site L → ℝ) (ψ : Wave (Site L)) :
    (near σ r μ e f H A ψ)^2 ≤
      Ray.budget r (4000000*b) μ f H A ψ * Spectral.mass ψ e := by
  rw [near_eq σ]
  refine (Ray.first hr hf (fun i => filter_idle (ht i) σ)
    (fun i => filter_bound hz (hb i)) hp hm e H ψ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Spectral.mass_nonneg _ _)
  have hr' := zero_lt_one.trans hr
  have hv := volume_pos L
  exact add_le_add (mul_le_mul_of_nonneg_left (filter_load hz ..) (by positivity)) le_rfl

open Ascent Filter Topology
variable {x z δ C ε : ℝ}

theorem first_channel (hz : Bounded σ) (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (ht : ∀ i x, idle r (A i x)) (hb : ∀ i x w, ‖A i x w‖ ≤ b*‖w‖)
    (s : Zone x z) (hd : 0 < δ) (hδ : δ * width x z ≤ 1/20)
    (hc : 0 < C) (hh : ∀ i k, |H i k| ≤ C / width x z)
    (hi : ∀ i, √(area (H i)) ≤ C*L*z/x) (hm : Spectral.mass ψ f ≤ 2*x^4*volume L)
    (hε : Ray.factor J (4000000*b) C δ * x*z^3 ≤ ε)
    (hA : Ray.loadSq r H A ψ ≤ a*volume L/width x z) (e : Site L → ℝ) :
    width x z * (near σ r (Ray.offset L δ x z) e f H A ψ)^2 ≤
      (r*a + ε*volume L) * Spectral.mass ψ e := by
  have hx := s.pos
  have hz' := s.zpos
  have hr' := zero_lt_one.trans hr
  have hv := volume_pos L
  have hw : 0 < width x z := by rw [width]; positivity
  have hg := first_near hz hr hf ht hb (Ray.law_nonneg _) (Ray.spread (L:=L) (by positivity) hδ).1 e H ψ
  refine (mul_le_mul_of_nonneg_left hg hw.le).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Spectral.mass_nonneg _ _)
  rw [Ray.budget,mul_add]
  refine add_le_add ?_ ((Ray.scaled s hd hδ hc (4000000*b) hh hi hm).trans
    (mul_le_mul_of_nonneg_right hε hv.le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA
    (div_nonneg hr'.le hv.le)) hw.le).trans_eq ?_
  field_simp

end Sieve
end Moat
