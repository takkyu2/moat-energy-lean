module

public import Moat.SorrelTransfer
public import Moat.AlderBudget

/-! # Separate budgets and a pointwise transfer estimate for the filtered tests
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sorrel
open Moat.Chords Moat.Spectral Moat.Pane Moat.Cloud Moat.Receiver Moat.Mirror
open Moat.LocalTest Moat.Aperture Moat.Across Moat.Guard Moat.Escort
variable {L : ℕ} [NeZero L] {Z W S : Finset (Site L)}
    {I J K E H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype E] [Fintype H]
    {V : Site L → Bool × K → Op I (Site L)}
    {f g : Site L → ℝ} {U : J → Site L → ℝ} {i j l n : I}
    {a b d β t r B : ℝ} {ha : 0 < a}
local notation "𝔸" => send d β b i j l W f g U ha i f
local notation "𝔹" => send d β b i j l W f g U ha j g
local notation "𝛘" => Roving.pad Z W r
local notation "𝑮" => Escort.price I d r t a β

open Moat.Aegis
variable {δ s a₀ c₀ b₀ : ℝ} {h₀ : 0 < a₀} {hc : 0 < c₀} {ψ : Wave (Site L)}
    {i₀ i₁ i₂ i₃ i₄ i₅ : I} {P : Bool × K → Site L → ℝ} {e : E → Site L → ℝ}
    {Q : Bool → H → Site L → ℝ} {f₀ : Site L → ℝ} {q : K → Site L}
local notation "𝑯" => main I d S
local notation "𝒘" => record I d ψ
local notation "𝑅" => ((102*δ*L)^2*Spectral.occ ψ (univ \ S))
local notation "𝔘" => Aegis.front δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝔙" => Aegis.rear δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝑻" => combine 𝔸 𝔹 𝛘 q 𝔙
local notation "𝛬" => ((2+2*(Mirror.fee I d/2)^2)/a₀)
local notation "𝕬" => applyTo 𝔸 𝔘
local notation "𝕭" => Sill.give d i₀ (groups P) (carry 𝔸 𝔙)
local notation "𝔛" => Aegis.base δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
variable {ε : ℝ}

open Moat.Dual
local notation "𝑭" => port d i₀ P
local notation "𝑮₀" => Aegis.reserve δ a₀ d s i₁ i₂ i₄ i₅ e Q S
local notation "𝒖" => start d i₃ f₀ hc
local notation "𝕮" => carry 𝔸 𝔙


theorem front_point (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (y : Site L) (v : Wave (Space I (Site L))) :
    4*a₀*‖∑ o, 𝔘 o y v‖^2 +
      ∑ k, ‖lower (𝑭 y k) (∑ o, 𝔘 o y v) - (a₀:ℂ) • 𝔙 y k v‖^2 ≤
      localMass (𝑭 y) v := by
  have hp := separated h.left h.right h.mi h.ni δ a₀ d s P e Q S y
  have hf := seed_size hd ht i₃ y
  have hh := (transfer hp h₀ (𝒖 y v)).trans
    (seed_through hf hc (fun k => Mirror.separate h.seed _ _ _) v)
  simp only [localMass,map_sub,map_smul] at hh
  rw [Aegis.front,view_sum]
  exact hh

theorem rear_point (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (y : Site L) (v : Wave (Space I (Site L))) :
    4*a₀*(∑ k, ‖𝔙 y k v‖^2) + ‖𝒖 y v - (2:ℂ) • ∑ o, 𝔘 o y v‖^2 ≤ ‖v‖^2 := by
  have hp := separated h.left h.right h.mi h.ni δ a₀ d s P e Q S y
  rw [Aegis.front,view_sum]
  exact (cap hp h₀ (𝒖 y v)).trans (Record.seed_bound (seed_size hd ht i₃ y) hc v)

theorem filtered (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l)
    (y : Site L) (v : Wave (Space I (Site L))) :
    4*a₀*‖∑ o, 𝕭 o y v‖^2 +
      ∑ k, ‖lower (𝑭 y k) (∑ o, 𝕭 o y v) - (a₀:ℂ) • 𝕮 y k v‖^2 ≤
      localMass (𝑭 y) v := by
  have hb := send_bound hi hl d β b W f g U ha y
  have hh (k : Bool × K) : quiet (𝑭 y k) (𝔸 y) :=
    send_down (Mirror.separate hn.hi _ _ _) (fun _ => Mirror.separate hn.hj _ _ _)
      (fun _ => Mirror.separate hn.hl _ _ _) (Mirror.separate hn.hi _ _ _) β b W ha
  rw [Alder.primary hn]
  simp only [applyTo,carry,LinearMap.comp_apply,← map_sum]
  refine le_trans ?_ (front_point (δ:=δ) (s:=s) (e:=e) (Q:=Q) (S:=S) (P:=P)
    (h₀:=h₀) (hc:=hc) hd h ht y v)
  refine add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hb _) _) (by positivity)) (sum_le_sum ?_)
  intro k _
  rw [hh k _,← map_smul,← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _

theorem carried (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (y : Site L) (v : Wave (Space I (Site L))) :
    4*a₀*(∑ k, ‖𝕮 y k v‖^2) ≤ ‖v‖^2 := by
  have hb := send_bound hi hl d β b W f g U ha y
  have hp := rear_point (δ:=δ) (s:=s) (e:=e) (Q:=Q) (S:=S) (P:=P) (h₀:=h₀) (hc:=hc) hd h ht y v
  refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans hp)
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb _) _) (by positivity)

end Sorrel
end Moat
