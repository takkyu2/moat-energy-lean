module

public import Moat.LakeChoose

/-! # Counting shells and arcs in a dilute box
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shoal
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip

theorem small {i : ℕ} (hi : i < 100) (hb : 0 < b) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → x*z^i ≤ b := by
  filter_upwards [eventually_price (a:=1) hb] with z hz x p
  rw [←mul_le_mul_iff_left₀ p.zpos,mul_assoc,←pow_succ]
  exact (p.use hi).trans hz

theorem reach (p : Zone x z) (hH : 3 ≤ H) : 3 ≤ 4^⌈z^4⌉₊*𝒉 := by
  have hx := p.pos
  have hz := p.zpos
  have hw : 3*x^4 ≤ 𝒉 := by
    rw [depth]
    field_simp
    linarith only [p.use (by decide : 1 ≤ 100),hH]
  linarith only [Patchwork.reach p,mul_le_mul_of_nonneg_left hw
    (show (0:ℝ) ≤ 4^⌈z^4⌉₊ by positivity)]

theorem levels (p : Zone x z) (hH : 3 ≤ H) (ht : 𝒉 ≤ 3) :
    ∃ j : ℕ, √j ≤ 2*z^2 ∧ 3 ≤ 4^j*𝒉 ∧ 4^j*𝒉 ≤ 12 := by
  have he : ∃ i : ℕ, 3 ≤ 4^i*𝒉 := ⟨_,reach p hH⟩
  refine ⟨Nat.find he,(sqrt_le_sqrt (Nat.cast_le.mpr
    (Nat.find_min' he (reach p hH)))).trans (Patchwork.length p.one),Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero => rw [pow_zero,one_mul];linarith
  | succ j =>
    have hh := not_le.mp (Nat.find_min he (show j < Nat.find he by omega))
    rw [pow_succ',mul_assoc]
    linarith

theorem arcs (p : Zone x z) (_hα : 0 < α) (hα' : α ≤ 1/32)
    (hd : 0 < δ) (hl : x^4 ≤ 𝒆) (ht : 8*(32*𝒆) ≤ α) :
    ∃ n ≤ ⌈z^4⌉₊, ∃ d, 32*𝒆 ≤ d ∧ d ≤ 128*𝒆 ∧ Thicket.Grid d α n := by
  have he := Crest.width_pos p hd
  have hu : α ≤ 4^⌈z^4⌉₊*(8*(32*𝒆)) := hα'.trans ((by norm_num : (1:ℝ)/32 ≤ 1).trans
    ((Patchwork.reach p).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))
  obtain ⟨n,hn,d,hd,hb,hg⟩ := Thicket.grid (by positivity) ht hα' hu
  exact ⟨n,hn,d,hd,by linarith,hg⟩

end Shoal
end Moat
