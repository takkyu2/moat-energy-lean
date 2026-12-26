module

public import Moat.CedarSmall

/-! # One transverse mesh for every band wider than the radial smoothing
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cedar

open Moat.Chords Moat.Pane Moat.Spectral Moat.Across Moat.Shear Moat.EdgeMask
open Moat.Tray Moat.Cloud
variable {L N j : ℕ} [NeZero L] {Z X S : Finset (Site L)} {k p q i : Site L}
    {θ τ r b d u σ h t e R α η a c ε : ℝ} {o : Bool}
    {f g₀ : Site L → ℝ} {H F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L u
local notation "𝒵" => pieces L r
local notation "𝚫" => (2*((6:ℕ):ℝ)*u)

variable {n : ℕ} (s : Layout L θ τ r b u σ)
local notation "𝒟" => strip L θ σ b
local notation "𝒜" => high L θ u σ b
local notation "𝓕" => front L r τ b o
local notation "𝓗" => smooth L r τ b u o
local notation "𝜈" => sleeve L θ u σ

local notation "𝓔" => mismatch L θ u σ b
local notation "𝓓" => (front L r τ b o - smooth L r τ b u o)
local notation "𝓑" => shell L (3*b)

open Moat.Dual Moat.Localized Moat.Record
variable {A B w : ℝ} {M : Family L Unit (Site L)}
local notation "𝚵" => Relay.rankFee L r (3*b) N
local notation "𝑬" => (h*√N)
local notation "𝚪" => (10^8*𝚵*(𝑬/b))

local notation "𝓣" => front L r τ t o
local notation "𝓝" => Relay.rankFee L r (3*σ) N

open Moat.Mirror
variable {δ h₀ ω G : ℝ} {I : Type} [Fintype I] [Nonempty I]
    {T : Mirror.Test I L} {Q : Site L → Site L → ℝ} {l : I}
local notation "𝒮" => edges L (16*δ^2) h₀
local notation "𝜂" => (e*(τ/4)/10^9)
local notation "𝓜" => Grove.Mesh L 6 d e (τ/4) (3*b) R σ
local notation "𝓥" => (fun k => Reed.put ω l (Q k) T)
local notation "𝕄" => Reed.family ω l c Q T

variable {y : ℝ}

omit [NeZero L] in
theorem grow (h₀ : 0 < y) (ht : y ≤ τ) (ht' : τ ≤ 1) (hr : 96*r ≤ R)
    (hg : Grove.Mesh L 6 d e (y/4) (3*(r*y)) R σ) :
    Grove.Mesh L 6 d e (τ/4) (3*(r*τ)) R σ := by
  have hc := hg.grid
  have h₁ : e*(y/4)/10^9 ≤ e*(τ/4)/10^9 := by
    have := hg.cost
    gcongr
  have h₂ : e*(τ/4)/10^9 ≤ τ/4 := by
    have := h₀.trans_le ht
    nlinarith only [this,mul_le_mul_of_nonneg_right hg.unit this.le]
  have h₃ : τ/4 ≤ 1 := by linarith
  have h₄ : (y/4)^2 ≤ (τ/4)^2 := by gcongr
  refine ⟨⟨hc.angle.trans_le (by gcongr),hc.radius,hc.small,?_,hc.mesh,
    hc.tip.trans_le h₁,h₂,h₂.trans h₃,hc.drift.trans h₁,
    hc.residual.trans (mul_le_mul_of_nonneg_right h₁ hg.pos.le)⟩,
    hg.pos,hg.small,hg.margin.trans h₄,h₃,hg.cost,hg.unit,hg.logs,hg.mesh,
    hg.points,hg.step_pos,hg.step_le,hg.gain,hg.range⟩
  linarith only [hc.jump,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)]

omit [NeZero L] in
theorem same (hr : 0 < r) (hw : 0 < w) (hs : r*σ ≤ w^2)
    (ht : 0 < τ) (hl : r*τ ≤ σ) : Ladder.selected r w τ = r*τ := by
  refine min_eq_left ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow w,sq_sqrt ht.le]
  calc
    _ = (r*(r*τ))*τ := by ring
    _ ≤ w^2*τ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hl hr.le).trans hs) ht.le

end Cedar
end Moat
