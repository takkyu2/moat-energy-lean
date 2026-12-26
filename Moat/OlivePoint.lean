module

public import Moat.OliveDrift

/-! # Pointwise near-equality with a commuting seed, before the moving correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Olive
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

open Moat.Sorrel
local notation "𝑺" => (fun y => 𝔸 y ∘ₗ 𝒖 y)
local notation "𝑷" => (fun y v => ∑ o, 𝕭 o y v)
local notation "𝑸" => (fun y v => ‖𝑷 y v‖^2 + a₀*∑ k, ‖𝕮 y k v‖^2)
local notation "𝒎" => (fun y v => a₀*‖v‖^2 + localMass (𝑭 y) v)
local notation "𝑬" => (fun y v => 𝒎 y v - 4*a₀*𝑸 y v)


local notation "𝑿" => (fun y v => ∑ k, ‖lower (𝑭 y k) (𝑺 y v) - ((2*a₀:ℝ):ℂ) • 𝕮 y k v‖^2)

theorem floor (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l)
    (y : Site L) (v : Wave (Space I (Site L))) :
    𝑸 y v ≤ Valve.budget (𝑭 y) (𝑮₀ y) h₀ (𝒖 y v) := by
  have hb := send_bound hi hl d β b W f g U ha y
  rw [Alder.primary hn]
  simp only [applyTo,carry,LinearMap.comp_apply,←map_sum,Aegis.front,view_sum]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb _) 2) h₀.le)

theorem unweighted (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l)
    (y : Site L) (v : Wave (Space I (Site L))) :
    slack (𝑭 y) h₀ v ≤ 𝑬 y v := by
  have hp := separated h.left h.right h.mi h.ni δ a₀ d s P e Q S y
  have hf := seed_size hd ht i₃ y
  have hh : ∀ k w, lower (𝑭 y k) (𝒖 y w) = 𝒖 y (lower (𝑭 y k) w) :=
    fun _ _ => Record.seed_free hc (Mirror.separate h.seed.symm _ _ _) _
  have h₁ := save hp (Record.seed_bound hf hc) hh h₀ v
  rw [le_sub_iff_add_le',add_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Olive.floor hi hl hn y v)
    (by positivity))).trans (by rw [add_comm];exact h₁)

set_option maxHeartbeats 1000000 in
theorem errors (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l)
    (y : Site L) (v : Wave (Space I (Site L))) :
    a₀*‖𝑺 y v - (2:ℂ) • 𝑷 y v‖^2 + 𝑿 y v ≤
    a₀*‖𝒖 y v - (2:ℂ) • Valve.gate (𝑭 y) (𝑮₀ y) h₀ (𝒖 y v)‖^2 +
      localMass (𝑭 y) (offset (Guard.join (𝑭 y) (𝑮₀ y)) h₀ (𝒖 y v)) := by
  have hb := send_bound hi hl d β b W f g U ha y
  have hh (k : Bool × K) : quiet (𝑭 y k) (𝔸 y) :=
    send_down (Mirror.separate hn.hi _ _ _) (fun _ => Mirror.separate hn.hj _ _ _)
      (fun _ => Mirror.separate hn.hl _ _ _) (Mirror.separate hn.hi _ _ _) β b W ha
  rw [Alder.primary hn]
  simp only [applyTo,carry,LinearMap.comp_apply,←map_sum,Aegis.front,view_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ h₀.le) (sum_le_sum ?_)
  · rw [←map_smul,←map_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _) 2
  intro k _
  rw [hh k _,←map_smul,←map_sub]
  conv => rhs; rw [offset,map_sub,map_smul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) 2

theorem point (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l)
    (y : Site L) (v : Wave (Space I (Site L))) :
    a₀*‖𝑺 y v - (2:ℂ) • 𝑷 y v‖^2 + 𝑿 y v ≤ 𝑬 y v := by
  have hp := separated h.left h.right h.mi h.ni δ a₀ d s P e Q S y
  have hf := seed_size hd ht i₃ y
  have hm : localMass (𝑭 y) (𝒖 y v) ≤ localMass (𝑭 y) v :=
    seed_through hf hc (fun k => Mirror.separate h.seed _ _ _) v
  rw [le_sub_iff_add_le']
  refine (add_le_add (mul_le_mul_of_nonneg_left (Olive.floor hi hl hn y v)
    (by positivity)) (errors hi hl hn y v)).trans ?_
  exact (halve hp h₀ (𝒖 y v)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Record.seed_bound hf hc v) h₀.le) hm)

end Olive
end Moat
