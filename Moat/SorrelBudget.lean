module

public import Moat.SorrelPrimary

/-! # Saturation estimates for the true pair and trimer fields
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


variable {T : Bool → Mirror.Test I L} {V' : Site L → Bool × K → Op I (Site L)}

def mismatch (d a₀ : ℝ) (i₀ : I) (P : Bool × K → Site L → ℝ)
    (T : Bool → Mirror.Test I L) (V : Site L → Bool × K → Op I (Site L))
    (ψ : Wave (Site L)) :=
  ∑ y, ∑ k, ‖lower (port d i₀ P y k) (∑ o, T o y (record I d ψ)) -
    (a₀:ℂ) • V y k (record I d ψ)‖^2

omit [Nonempty I] in
theorem mismatch_nonneg : 0 ≤ mismatch d a₀ i₀ P T V ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Nonempty I] in
theorem mismatch_add :
    mismatch d a₀ i₀ P T (V+V') ψ ≤
      2*mismatch d a₀ i₀ P T V ψ + 2*a₀^2*Relay.energy d V' ψ := by
  rw [mismatch,mismatch,Relay.energy,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  simp only [Pi.add_apply,LinearMap.add_apply,smul_add,← sub_sub]
  rw [sub_eq_add_neg (_ - _)]
  have hh := Escort.young zero_lt_one
    (lower (𝑭 y k) (∑ o, T o y 𝒘) - (a₀:ℂ) • V y k 𝒘) (-((a₀:ℂ) • V' y k 𝒘))
  rw [norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hh
  linarith only [hh]

omit [Nonempty I] in
theorem rear_add (hε : 0 < ε) :
    Relay.energy d (V+V') ψ ≤
      (1+ε)*Relay.energy d V ψ+(1+1/ε)*Relay.energy d V' ψ := by
  rw [Relay.energy,Relay.energy,Relay.energy,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [Pi.add_apply,LinearMap.add_apply]
  exact joint_list hε _ _

theorem pair_budget (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) :
    4*a₀*Ray.quota d 𝕭 ψ + mismatch d a₀ i₀ P 𝕭 𝕮 ψ ≤ ∑ k, Spectral.mass ψ (P k) := by
  rw [Ray.quota,mismatch,mul_sum,← sum_add_distrib,← mass_pull hd i₀]
  exact sum_le_sum fun y _ => filtered hd h ht hi hl hn y 𝒘

theorem triple_budget (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hu : ‖ψ‖ = 1) :
    4*a₀*Relay.energy d 𝕮 ψ ≤ volume L := by
  rw [Relay.energy,mul_sum]
  refine (sum_le_sum fun y _ => carried hd h ht hi hl y 𝒘).trans_eq ?_
  rw [preserve I hd,hu,one_pow,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,mul_one]
  rfl

end Sorrel
end Moat
