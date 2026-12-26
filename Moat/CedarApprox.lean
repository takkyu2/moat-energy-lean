module

public import Moat.CedarMask

/-! # Approximation by a finite number of positive averages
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

theorem approx (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (hf : ∀ p, gap p k ≤ 2*n*u → |f p-a| ≤ c) : |level X f n k-a| ≤ c := by
  induction n generalizing k with
  | zero => exact hf k (by simp [gap_zero])
  | succ n ih =>
    have he (z : Site L) (hv : z ∈ X) : |level X f n (k+z)-a| ≤ c := by
      refine ih (fun p hp => hf p ?_)
      push_cast
      have hh := gap_shift z 0 k
      rw [zero_add,add_comm z k] at hh
      linarith only [hp,hh,ht z hv,gap_tri p (k+z) k]
    rw [level_succ,show (∑ z ∈ X, level X f n (k+z))/X.card-a =
      (∑ z ∈ X, (level X f n (k+z)-a))/X.card by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hx.ne'],
      abs_div,abs_of_pos hx,div_le_iff₀ hx]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum he).trans_eq (by
      rw [sum_const,nsmul_eq_mul,mul_comm]))

theorem linear (a : ℝ) (f g₀ : Site L → ℝ) (X : Finset (Site L)) (n : ℕ) (k : Site L) :
    level X f n k - level X g₀ n k * a = level X (fun p => f p-g₀ p*a) n k := by
  simp only [integrate,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]

theorem core_le (hθ : 0 < θ) (ht : 2*θ ≤ 1/4) (hb : b ≤ 1/4) (k : Site L) :
    |Axial.core θ b k| ≤ 1 := by
  have he := Axial.core_unit hθ ht hb k
  exact (abs_of_nonneg he.1).trans_le he.2

include s

theorem strip_unit : UnitMask 𝒟 := by
  have hθ := s.frame.1.trans_le s.scale
  intro k
  have hh := Axial.core_unit hθ s.tips (by linarith only [s.bound,s.short] : 2*b ≤ 1/4) k
  by_cases hk : height k ≤ 2*σ
  · simp only [strip,Pi.sub_apply,cap_eq,ite_eq_left hk,ite_eq_left (show height k ≤ 2*b by
      linarith only [hk,s.depth]),sub_self,le_refl,zero_le_one,and_self]
  simp only [strip,Pi.sub_apply,cap_eq,ite_eq_right hk,sub_zero]
  rwa [cap_eq] at hh

theorem high_unit : UnitMask 𝒜 := Vane.level_unit (strip_unit s) _ _

theorem strip_active (hk : 𝒟 k ≠ 0) :
    2*σ < height k ∧ height k ≤ 2*b ∧ ∃ o, jac o k ≤ 2*θ := by
  have hh := s.frame.1.trans_le s.scale
  rw [strip,Pi.sub_apply,cap_eq,cap_eq] at hk
  split at hk
  next hb =>
    split at hk
    · exact (hk (sub_self _)).elim
    next hv =>
      refine ⟨not_le.mp hv,hb,?_⟩
      by_contra! h
      exact hk (by simp [tips,fun o => tip_off hh (h o).le])
  next hb =>
    rw [ite_eq_right (show ¬height k ≤ 2*σ by linarith only [hb,s.depth]),sub_self] at hk
    contradiction

theorem high_active (hk : 𝒜 k ≠ 0) :
    σ < height k ∧ height k ≤ 3*b ∧ ∃ o, jac o k ≤ 3*θ := by
  obtain ⟨p,hp,he⟩ := Vane.level_at s.near hk
  have hp := hp.trans s.delta
  obtain ⟨h₁,h₂,o,ho⟩ := strip_active s he
  have hh : σ ≤ θ := by linarith only [s.pos,s.depth,s.bound,s.scale]
  exact ⟨by linarith only [hp,change_g p k,h₁,s.delta,s.pos],
    by linarith only [hp,change_g k p,gap_comm p k,h₂,s.delta,s.pos,s.depth],
    o,by linarith only [hp,ho,gap_comm p k,(perturb o p k).1,s.delta,s.pos,hh]⟩

end Cedar
end Moat
