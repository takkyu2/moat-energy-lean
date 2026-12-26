module

public import Moat.CedarVector

/-! # Two orientations of the radial tail for a short packet list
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

open Moat.Dual Moat.Localized Moat.Record
variable {A B w : ℝ} {M : Family L Unit (Site L)}
local notation "𝚵" => Relay.rankFee L r w N
local notation "𝑬" => (h*√N)

omit [NeZero L] in
theorem trim (hg : ∀ k, g₀ k ≠ 0 → k ∈ S) : cut S g₀ = g₀ := by
  funext k
  rw [cut]
  split
  · rfl
  next he => exact (by_contra fun hn => he (hg k (Ne.symm hn)))

theorem beyond (hg : ∀ k, g₀ k ≠ 0 → t < height k) :
    cut (univ \ shell L t) g₀ = g₀ := by
  refine trim fun k he => mem_sdiff.mpr ⟨mem_univ _,?_⟩
  exact fun hk => (hg k he).not_ge ((shell_iff ..).mp hk)

theorem inside (hg : ∀ k, g₀ k ≠ 0 → height k ≤ w) :
    cut (shell L w) g₀ = g₀ := trim fun _ he => (shell_iff ..).mpr (hg _ he)

theorem cost_le (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hh : 0 < h)
    (ht : 0 < t) (hl : Ribbon.Layer L r w) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (R : Finset (Site L)) :
    10^8*(A*B)*Relay.rankFee L r w (occ ψ R)*√(occ ψ (univ \ shell L t)) ≤
      10^8*(A*B)*𝚵*(𝑬/t) := by
  have hr := hl.pos.trans_le hl.le
  have hw := hl.pos
  refine mul_le_mul ?_ (Ladder.all_tail ψ hh he ht univ) (sqrt_nonneg _)
    (by unfold Relay.rankFee;positivity)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sqrt_le_sqrt (occ_le hψ _))) (by positivity)

theorem left (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hh : 0 < h)
    (ht : 0 < t) (hl : Ribbon.Layer L r w) (hz : Frame r Z) (hm : Free M)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : ∀ k, g₀ k ≠ 0 → t < height k) (hf : ∀ i k, F i k ≠ 0 → height k ≤ w)
    (h₁ : ∀ k, |g₀ k| ≤ A) (h₂ : Ribbon.Bounded Z (shell L w) B F)
    (h₃ : Ribbon.Short r (shell L w) F) :
    |line M ψ g₀ F| ≤ 10^8*(A*B)*𝚵*(𝑬/t) := by
  have hx := Ribbon.first hψ.unit hm hl hz h₂ h₃ (subset_refl _) hb ha
    (g:=g₀) (S:=univ \ shell L t) (fun k _ => h₁ k)
  rw [beyond hg,show (fun i => cut (shell L w) (F i)) = F from funext
    (fun i => inside (hf i))] at hx
  exact hx.trans (cost_le hψ he hh ht hl ha hb _)

theorem right (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hh : 0 < h)
    (ht : 0 < t) (hl : Ribbon.Layer L r w) (hz : Frame r Z) (hm : Free M)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : ∀ k, g₀ k ≠ 0 → height k ≤ w) (hf : ∀ i k, F i k ≠ 0 → t < height k)
    (h₁ : ∀ k, |g₀ k| ≤ A) (h₂ : Ribbon.Bounded Z (univ \ shell L t) B F)
    (h₃ : Ribbon.Short r (univ \ shell L t) F) :
    |line M ψ g₀ F| ≤ 10^8*(A*B)*𝚵*(𝑬/t) := by
  have hx := Ribbon.second hψ.unit hm hl hz h₂ h₃ (subset_refl (shell L w)) ha hb
    (g:=g₀) (fun k _ => h₁ k)
  rw [inside hg,show (fun i => cut (univ \ shell L t) (F i)) = F from funext
    (fun i => beyond (hf i))] at hx
  exact hx.trans (cost_le hψ he hh ht hl ha hb _)

end Cedar
end Moat
