module

public import Moat.EscortShift

/-! # Self-adjoint gate and the exact one-leg loss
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
variable {F₂ : K → X → ℂ} {G₂ : E → X → ℂ}

theorem cross (hp : Apart F₂ G₂) (v w : Wave X) :
    ⟪occ F₂ v,occ G₂ w⟫_ℂ = ⟪occ G₂ v,occ F₂ w⟫_ℂ := by
  rw [occ_right,occ_left]
  exact sum_congr rfl fun k _ => by rw [hp.lower,hp.lower,occ_left,occ_right]

theorem exchange (hp : Apart F₂ G₂) (a : ℝ) (v w : Wave X) :
    ⟪occ F₂ v,denominator (Guard.join F₂ G₂) a w⟫_ℂ =
      ⟪denominator (Guard.join F₂ G₂) a v,occ F₂ w⟫_ℂ := by
  rw [total,total,denom_apply,denom_apply,inner_add_right,inner_add_left,inner_add_right,
    inner_add_left,inner_smul_right,inner_smul_left,Complex.conj_ofReal,cross hp]
  congr 3
  rw [occ_left,occ_right]

theorem gate_adj (hp : Apart F₂ G₂) (ha : 0 < a) (v w : Wave X) :
    ⟪Valve.gate F₂ G₂ ha v,w⟫_ℂ = ⟪v,Valve.gate F₂ G₂ ha w⟫_ℂ := by
  simpa only [solution,Valve.gate,LinearMap.comp_apply] using
    exchange hp a (resolve (Guard.join F₂ G₂) ha v) (resolve (Guard.join F₂ G₂) ha w)

theorem paid {f : X → ℂ} (hp : Apart (singleton f) G₂) (ha : 0 < a)
    (hf : weight f ≤ a) (v : Wave X) :
    ‖Valve.gate (singleton f) G₂ ha (lower f v)-lower f v‖^2 ≤
      a*‖v‖^2 + localMass G₂ v := by
  have hh (w : Wave X) : response (singleton f) ha (lower f w) ≤ ‖w‖^2 := by
    have ht : Guard.trace (singleton f) ≤ a := by
      rw [Guard.trace,Fintype.sum_unique]
      exact hf
    simpa only [pull,Fintype.sum_unique,singleton] using portion ht ha w
  refine (absent hp ha _).trans ((defect_le hp ha _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hh v) ha.le) (sum_le_sum ?_)))
  intro k _
  rw [lower_comm]
  exact hh _

theorem guard_mass (hd : 1 < d) (hw : 0 < (W.card:ℝ)) (j l : I) (β b : ℝ)
    (g : Site L → ℝ) (U : J → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ y, localMass (reserve d β b j l W g U y) (record I d ψ) =
      β^2*Spectral.mass ψ g+b^2*∑ k, Spectral.mass ψ (U k) := by
  simp only [reserve,mass_join,scale_mass,list_mass,sum_add_distrib,←mul_sum,mass_pull hd,
    abs_of_nonneg (M_nonneg ..)]
  rw [sum_comm,←field_mass hd j]
  simp only [←sum_mul,M_swap W _ _,M_sum hw,one_mul,localMass]

theorem lost (hd : 1 < d) (hw : 0 < (W.card:ℝ)) (hj : i ≠ j) (hl : i ≠ l)
    (ha : 0 < a) (hf : Mirror.fee I d*(area f/volume L) ≤ a)
    (β b : ℝ) (g : Site L → ℝ) (U : J → Site L → ℝ) (hu : ‖ψ‖ = 1) :
    ∑ y, ‖send d β b i j l W f g U ha i f y (lower (Axial.field d i f y) (record I d ψ))-
      lower (Axial.field d i f y) (record I d ψ)‖^2 ≤
        a*volume L+β^2*Spectral.mass ψ g+b^2*∑ k, Spectral.mass ψ (U k) := by
  simp_rw [send,handle,arm_gate]
  refine (sum_le_sum (fun y _ => paid (separate hj hl d β b W f g U y) ha
    (seed_size hd hf i y) (record I d ψ))).trans_eq ?_
  rw [sum_add_distrib,guard_mass hd hw,preserve I hd,hu,sum_const,card_univ,nsmul_eq_mul,
    volume,card_site,Nat.cast_pow]
  ring

end Escort
end Moat
