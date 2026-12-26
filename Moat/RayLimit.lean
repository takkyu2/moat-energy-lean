module

public import Moat.RayWindow
public import Moat.AscentMesh

/-! # The first normal term is negligible uniformly in volume at dilute scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}

open Moat.Cloud
variable {Z : Finset (Site L)}


open Ascent Filter Topology
variable {x z δ C ε : ℝ}

def offset (L : ℕ) [NeZero L] (δ x z : ℝ) := law (part L (δ * width x z))

def factor (J : Type) [Fintype J] (b C δ : ℝ) :=
  (Fintype.card J:ℝ)^2 * 64*C^2*b^2/δ

theorem scaled (s : Zone x z) (hd : 0 < δ) (hδ : δ * width x z ≤ 1/20)
    (hc : 0 < C) (b : ℝ) (hh : ∀ i k, |H i k| ≤ C / width x z)
    (hi : ∀ i, √(area (H i)) ≤ C*L*z/x) (hm : Spectral.mass ψ f ≤ 2*x^4*volume L) :
    width x z * (normalPrice (offset L δ x z) H * (b^2 * Spectral.mass ψ f)) ≤
      (factor J b C δ * x*z^3) * volume L := by
  have hx := s.pos
  have hz := s.zpos
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hv := volume_pos L
  have hw : 0 < width x z := by rw [width]; positivity
  have hp := (spread (L:=L) (by positivity) hδ).2
  have hn := (normal_le hh hi (by positivity) (offset L δ x z)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (sq_nonneg _))
  have hf := Spectral.mass_nonneg ψ f
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hn
    (mul_le_mul_of_nonneg_left hm (sq_nonneg b)) (by positivity) (by positivity)) hw.le).trans_eq ?_
  rw [factor,width]
  field_simp
  ring

theorem eventually_small (J : Type) [Fintype J] (b C δ : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ x : ℝ, Zone x z → factor J b C δ * x*z^3 ≤ ε := by
  filter_upwards [eventually_price (a:=factor J b C δ) hε] with z h x s
  have hx := s.pos
  have hz := s.zpos
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x*z^3),
    mul_le_mul_of_nonneg_left (s.use (by decide : 4 ≤ 100)) hε.le]

theorem first_channel (hz : Admissible d Z) (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (ht : ∀ i x, idle r (A i x)) (hb : ∀ i x w, ‖A i x w‖ ≤ b*‖w‖)
    (s : Zone x z) (hd : 0 < δ) (hδ : δ * width x z ≤ 1/20)
    (hc : 0 < C) (hh : ∀ i k, |H i k| ≤ C / width x z)
    (hi : ∀ i, √(area (H i)) ≤ C*L*z/x) (hm : Spectral.mass ψ f ≤ 2*x^4*volume L)
    (hε : factor J (4000000*b) C δ * x*z^3 ≤ ε)
    (hA : loadSq r H A ψ ≤ a*volume L/width x z) (e : Site L → ℝ) :
    width x z * (near Z d r (offset L δ x z) e f H A ψ)^2 ≤
      (r*a + ε*volume L) * Spectral.mass ψ e := by
  have hx := s.pos
  have hz' := s.zpos
  have hr' := zero_lt_one.trans hr
  have hv := volume_pos L
  have hw : 0 < width x z := by rw [width]; positivity
  have hg := first_near hz hr hf ht hb (law_nonneg _) (spread (L:=L) (by positivity) hδ).1 e H ψ
  refine (mul_le_mul_of_nonneg_left hg hw.le).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Spectral.mass_nonneg _ _)
  rw [budget,mul_add]
  refine add_le_add ?_ ((scaled s hd hδ hc (4000000*b) hh hi hm).trans
    (mul_le_mul_of_nonneg_right hε hv.le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA
    (div_nonneg hr'.le hv.le)) hw.le).trans_eq ?_
  field_simp

end Ray
end Moat
