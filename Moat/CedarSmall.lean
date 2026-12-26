module

public import Moat.CedarMiddle

/-! # Below the smoothing width the core suffices, with a single radial tail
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

theorem trunc (s₀ : Layout L θ τ r σ u σ) (ht : t ≤ σ) :
    𝜈 - Axial.core θ t = cut (univ \ shell L t) 𝜈 := by
  funext k
  rw [Pi.sub_apply,cap_eq,cut]
  split
  next hk =>
    rw [sleeve_low s₀ (hk.trans ht),sub_self,ite_eq_right
      (fun hm => (Finset.mem_sdiff.mp hm).2 ((shell_iff ..).mpr hk))]
  next hk =>
    rw [sub_zero,ite_eq_left (mem_sdiff.mpr ⟨mem_univ _,fun hm => hk ((shell_iff ..).mp hm)⟩)]

theorem low (s₀ : Layout L θ τ r σ u σ) (hψ : State .hard N ψ)
    (he : kinetic ψ ≤ h^2*N) (hh : 0 < h) (hm : Free M)
    (ht₀ : h ≤ t) (ht : t ≤ σ) :
    |line M ψ 𝜈 𝓣-line M ψ (Axial.core θ t) 𝓣| ≤
      10^8*𝓝*(𝑬/t) := by
  have hσ := s₀.pos
  have h₁ := s₀.bound
  have h₂ := s₀.short
  have h₃ := narrow_layer s₀
  have hτ := s₀.frame.1.trans_le s₀.side
  rw [←Relay.line_diff,trunc s₀ ht,front_eq]
  have hx := Relay.first (S:=univ \ shell L t) hψ.unit hm s₀.frame (outer_unit hτ o)
    (show shell L t ⊆ shell L (3*σ) from fun _ hk =>
      (shell_iff ..).mpr (by linarith only [ht,hσ,(shell_iff ..).mp hk]))
    h₃.pos (by linarith only [h₁,h₂]) h₃.le h₃.mesh zero_le_one
    (fun k _ => unit_abs (sleeve_unit s₀) k)
  refine hx.trans ?_
  have hr := s₀.frame.1
  have hx' := cost_le hψ he hh (hh.trans_le ht₀) h₃ zero_le_one zero_le_one (shell L t)
  simp only [mul_one] at hx' ⊢
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (1000:ℝ) ≤ 10^8) (by unfold Relay.rankFee;positivity))
    (sqrt_nonneg _)) hx'

theorem small (s₀ : Layout L θ τ r σ u σ) (hψ : State .hard N ψ)
    (he : kinetic ψ ≤ h^2*N) (hm : Free M) (hs : Spoke.Slice L h (r*τ) r θ τ)
    (hj : 3 ≤ 4^j*h) (hθ : 8*θ ≤ τ) (hr' : r^2 ≤ θ^3) (hτ : τ ≤ 1/32)
    (ht₀ : h ≤ t) (ht : t ≤ σ) (ht' : t ≤ r*τ) (ω d : ℝ) (S : Finset (Site L)) :
    |line M ψ 𝜈 𝓣| ≤ price ψ o N j θ τ r t σ h t ω d S := by
  have h₁ := low (o:=o) s₀ hψ he hs.pos hm ht₀ ht
  have h₂ := Canopy.axis hψ hm s₀.frame hs he hj hθ hr' hτ ht₀ ht' le_rfl o
  have ha := abs_sub_le (line M ψ 𝜈 𝓣) (line M ψ (Axial.core θ t) 𝓣) 0
  rw [sub_zero,sub_zero] at ha
  have hh := hs.pos
  have hp := hh.trans_le ht₀
  have hr := hs.rpos
  have h₃ : 0 ≤ 10^8*Relay.rankFee L r (3*t) N*(𝑬/t) := by
    unfold Relay.rankFee;positivity
  have h₄ : 0 ≤ logarithmic ω τ σ d S ψ := by unfold logarithmic;positivity
  change |line M ψ (Axial.core θ t) 𝓣| ≤ _ at h₂
  unfold price
  linarith only [h₁,h₂,ha,h₃,h₄]

end Cedar
end Moat
