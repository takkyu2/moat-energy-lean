module

public import Moat.EscortLoss

/-! # Readout after insertion of a second independent gate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Escort
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
open Moat.Localized
variable {X : Type} [Fintype X]
    {v₀ : J → Site L → Wave (Space I (Site L))} {G : Site L → E → Space I (Site L) → ℂ}
    {κ : Site L → ℝ} {H₀ : Site L → Space I (Site L) → ℂ}
local notation "𝓚" => Cloud.K W (thick L r)
open Moat.Guard Moat.Valve
variable {F₁ : Site L → Space I (Site L) → ℂ}
    {u₀ : J → Site L → Wave (Space I (Site L))}
    {J₀ : Type} [Fintype J₀] {R₀ : Site L → J₀ → Space I (Site L) → ℂ}
variable {U : J → Site L → ℝ} {i j l h : I} {φ : Space I (Site L) → ℂ}
    {B₀ : Site L → ℝ} {v₁ : Wave (Space I (Site L))}
variable {T : Bool → Mirror.Test I L} {P₀ : Mirror.Test I L}
def applyTo (H : Mirror.Test I L) (T : Bool → Mirror.Test I L) (o : Bool) (y : Site L) :=
  H y ∘ₗ T o y

theorem read_diff (hd : 1 < d) (hj : i ≠ j) (hl : i ≠ l) (ha : 0 < a)
    (β b : ℝ) (W : Finset (Site L)) (f g : Site L → ℝ) (U : J → Site L → ℝ)
    (T : Bool → Mirror.Test I L) (ψ : Wave (Site L)) :
    let H := send d β b i j l W f g U ha i f
    let v := record I d ψ
    readout d (applyTo H T) f f ψ - readout d T f f ψ =
    ∑ y, (⟪raise (freeMode I d (packet f y)) (∑ o, T o y v),
      H y (lower (Axial.field d i f y) v)-lower (Axial.field d i f y) v⟫_ℂ).re := by
  intro H v
  rw [readout_eq,readout_eq,←sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hs (p q : Wave (Space I (Site L))) : ⟪H y p,q⟫_ℂ = ⟪p,H y q⟫_ℂ := by
    dsimp only [H,send,handle]
    rw [arm_gate,gate_adj (separate hj hl d β b W f g U y)]
  have hi : idle d (H y) := send_idle d β b i j l W f g U ha i f y
  dsimp only [applyTo,LinearMap.comp_apply,v,Axial.field]
  rw [←map_sum,hs,inner_sub_right,raise_adj,raise_adj,private_lower hd,hi.free _,free_lower I hd,
    Complex.sub_re]

theorem transfer (hd : 1 < d) (hi : ∀ y, idle d (P₀ y))
    (ht : ∀ y v, ‖P₀ y v‖ ≤ ‖v‖) (hu : ‖ψ‖ = 1) (f : Site L → ℝ) :
    ∑ y, ‖raise (freeMode I d (packet f y)) (P₀ y (record I d ψ))‖^2 ≤
      Spectral.mass ψ f + d*area f := by
  simp_rw [generated hd (hi _)]
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · exact (sum_le_sum (fun y _ => pow_le_pow_left₀ (norm_nonneg _)
      (ht y (record I d (lower (packet f y) ψ))) 2)).trans_eq (by
        simp only [preserve I hd,packet_mass])
  have hd' := zero_lt_one.trans hd
  refine (sum_le_sum (fun y _ => mul_le_of_le_one_right
    (mul_nonneg hd'.le (weight_nonneg _)) (pow_le_one₀ (norm_nonneg _)
      ((ht y _).trans_eq ((preserve I hd ψ).trans hu))))).trans ?_
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (packet_weight f y) hd'.le).trans_eq ?_
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]
  have hv := volume_pos L
  rw [←volume]
  field_simp

theorem signal (hd : 1 < d) (hw : 0 < (W.card:ℝ)) (hj : i ≠ j) (hl : i ≠ l)
    (ha : 0 < a) (hf : Mirror.fee I d*(area f/volume L) ≤ a)
    (β b : ℝ) (g : Site L → ℝ) (U : J → Site L → ℝ) (hu : ‖ψ‖ = 1)
    (hi : ∀ o y, idle d (T o y)) (ht : ∀ y v, ‖∑ o, T o y v‖ ≤ ‖v‖) :
    (readout d (applyTo (send d β b i j l W f g U ha i f) T) f f ψ-readout d T f f ψ)^2 ≤
      (Spectral.mass ψ f + d*area f)*
        (a*volume L+β^2*Spectral.mass ψ g+b^2*∑ k, Spectral.mass ψ (U k)) := by
  have hh := transfer (P₀:=fun y => ∑ o, T o y) hd
    (fun y => idle_sum _ (fun o => hi o y)) (fun y v => by rw [LinearMap.sum_apply]; exact ht y v) hu f
  simp only [LinearMap.sum_apply] at hh
  rw [read_diff hd hj hl]
  exact (re_sum_bound ..).trans (mul_le_mul hh (lost hd hw hj hl ha hf β b g U hu)
    (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans hh))

end Escort
end Moat
