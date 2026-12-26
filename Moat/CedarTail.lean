module

public import Moat.CedarApprox

/-! # A small angular discrepancy and a high radial boundary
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

def mismatch (L : ℕ) [NeZero L] (θ u σ b : ℝ) :=
  Axial.core (L:=L) θ (2*b) - sleeve L θ u σ - high L θ u σ b
local notation "𝓔" => mismatch L θ u σ b

include s

theorem sleeve_live (hk : 𝜈 k ≠ 0) : height k ≤ 3*σ := by
  obtain ⟨p,hp,he⟩ := Vane.level_at s.near (left_ne_zero_of_mul hk)
  have hp := hp.trans s.delta
  have hh : height p ≤ 2*σ := shell_iff p _ |>.mp (by by_contra hn;exact he (by simp [Cloud.base,hn]))
  linarith only [s.delta,s.pos,hp,hh,change_g k p,gap_comm p k]

theorem sleeve_low (hk : height k ≤ σ) : 𝜈 k = tips θ k := by
  rw [sleeve,Vane.radial_one s.ready s.near (by norm_num;linarith only [s.pos,s.motion,hk]),one_mul]

theorem sleeve_unit : UnitMask 𝜈 := by
  intro k
  by_cases hk : 𝜈 k = 0
  · simp [hk]
  have ht := tips_unit (s.frame.1.trans_le s.scale) s.tips
    (show height k ≤ 1/4 by linarith only [sleeve_live s hk,s.depth,s.bound,s.short])
  have hr := Vane.level_unit (Cloud.base_unit (shell L (2*σ))) 𝒳 6 k
  exact ⟨mul_nonneg hr.1 ht.1,(mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩

theorem error_live (hk : 𝓔 k ≠ 0) : σ < height k ∧ height k ≤ 3*b := by
  rw [mismatch,Pi.sub_apply,Pi.sub_apply,cap_eq] at hk
  constructor
  · by_contra! hh
    have hv : 𝒜 k = 0 := by by_contra hn;exact hh.not_gt (high_active s hn).1
    exact hk (by rw [ite_eq_left (show height k ≤ 2*b by linarith only [hh,s.pos,s.depth]),
      sleeve_low s hh,hv,sub_self,sub_self])
  by_contra! hh
  have hv : 𝒜 k = 0 := by by_contra hn;exact hh.not_ge (high_active s hn).2.1
  have hu : 𝜈 k = 0 := by by_contra hn;linarith only [hh,sleeve_live s hn,s.depth]
  exact hk (by rw [ite_eq_right (show ¬height k ≤ 2*b by linarith only [hh,s.pos,s.depth]),
    hv,hu,sub_self,sub_self])

theorem error_size (k : Site L) : |𝓔 k| ≤ 2 := by
  have h₁ := Axial.core_unit (s.frame.1.trans_le s.scale) s.tips
    (by linarith only [s.bound,s.short] : 2*b ≤ 1/4) k
  have h₂ := sleeve_unit s k
  have h₃ := high_unit s k
  rw [mismatch,Pi.sub_apply,Pi.sub_apply,abs_le]
  constructor <;> linarith

theorem error_small (hk : height k ≤ b) : |𝓔 k| ≤ 20*𝚫/θ := by
  have ht := s.frame.1.trans_le s.scale
  rw [mismatch,Pi.sub_apply,Pi.sub_apply,cap_eq,ite_eq_left
    (show height k ≤ 2*b by linarith only [hk,s.pos,s.depth])]
  have he : tips θ k - 𝜈 k - 𝒜 k =
      -(level 𝒳 (fun p => 𝒟 p - Cloud.base (shell L (2*σ)) p * (-tips θ k)) 6 k - tips θ k) := by
    rw [←linear,sleeve,Vane.radial,high]
    ring
  rw [he,abs_neg]
  apply approx s.ready s.near
  intro p hp
  have h₀ := hp.trans s.delta
  have hb : height p ≤ 2*b := by linarith only [change_g p k,h₀,hk,s.delta,s.depth,s.pos]
  rw [strip,Pi.sub_apply,cap_eq,cap_eq,ite_eq_left hb]
  simp only [Cloud.base,shell_iff]
  split
  · simp only [one_mul,sub_self,sub_neg_eq_add,zero_add,abs_zero]
    have := s.smooth
    positivity
  simp only [zero_mul,sub_zero]
  exact (tips_lip ht p k).trans (by gcongr)

end Cedar
end Moat
