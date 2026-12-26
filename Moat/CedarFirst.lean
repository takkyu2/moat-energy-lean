module

public import Moat.CedarCost

/-! # Moving the axial boundary without paying the ratio of the radial widths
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

theorem remove_low (hg : f k - cut (shell L t) f k ≠ 0) : t < height k := by
  by_contra! he
  exact hg (by simp only [cut,shell_iff,ite_eq_left he,sub_self])

omit [NeZero L] in
theorem unit_abs (hg : UnitMask f) (k : Site L) : |f k| ≤ 1 :=
  (abs_of_nonneg (hg k).1).trans_le (hg k).2

include s

theorem cost_shift (hs : A*b ≤ σ) (hh : 0 < h) :
    10^8*(A*1)*𝚵*(𝑬/σ) ≤ 𝚪 := by
  have hb := s.pos.trans_le s.depth
  have ht := s.pos
  have he : 0 ≤ 𝚵 := by unfold Relay.rankFee;positivity
  rw [show 10^8*(A*1)*𝚵*(𝑬/σ) = (10^8*𝚵)*(A*(𝑬/σ)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)

  rw [←mul_div_assoc,div_le_div_iff₀ ht hb]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 𝑬 by positivity)]

theorem axial_error (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hh : 0 < h)
    (hm : Free M) (hu : 1100*𝚫 ≤ σ) :
    |line M ψ 𝓔 𝓕| ≤ 3*𝚪 := by
  let a := 20*𝚫/θ
  let g := cut (shell L b) 𝓔
  have ht := s.frame.1.trans_le s.scale
  have hs := s.pos.trans_le s.depth
  have h₀ := s.smooth
  have ha : 0 ≤ a := by unfold a;positivity
  have hx : a*b ≤ σ := by
    rw [show a*b = (20*𝚫*b)/θ by unfold a;ring,div_le_iff₀ ht]
    have hb : b ≤ θ := by linarith only [s.bound,s.scale,s.frame.1]
    exact mul_le_mul (by linarith only [hu,show 0 ≤ 𝚫 by positivity]) hb hs.le s.pos.le
  have hF : ∀ i k, 𝓕 i k ≠ 0 → height k ≤ 3*b :=
    fun i k hk => by linarith only [(original_live s hk).1,hs]
  have hl : |line M ψ g 𝓕| ≤ 𝚪 := by
    refine (left hψ he hh s.pos s.layer s.frame hm ha zero_le_one ?_ hF ?_
      (original_bound s _) (short_front s _)).trans (cost_shift (N:=N) s hx hh)
    · intro k hk
      exact (error_live s (k:=k) (fun h => hk (by simp [g,cut,h]))).1
    intro k
    unfold g
    rw [cut]
    split
    next hk => exact error_small s ((shell_iff ..).mp hk)
    rwa [abs_zero]
  have hr : |line M ψ (𝓔-g) 𝓕| ≤ 2*𝚪 := by
    refine (left hψ he hh hs s.layer s.frame hm (by norm_num : (0:ℝ) ≤ 2) zero_le_one
      (fun _ hk => remove_low (t:=b) (f:=𝓔) hk) hF ?_ (original_bound s _) (short_front s _)).trans_eq (by ring)
    intro k
    simp only [cut]
    split
    · simp
    rw [sub_zero]
    exact error_size s k
  rw [Relay.line_diff] at hr
  have hd := abs_sub_le (line M ψ 𝓔 𝓕) (line M ψ g 𝓕) 0
  rw [sub_zero,sub_zero] at hd
  linarith only [hr,hl,hd]

end Cedar
end Moat
