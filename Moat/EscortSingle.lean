module

public import Moat.EscortNormal

/-! # A single guarded leg without an additional seed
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
def singleton (f : X → ℂ) (_ : Unit) := f

def shaft (f : X → ℂ) (G : E → X → ℂ) (ha : 0 < a) :=
  arm (singleton f) G ha ()

theorem arm_norm (f : X → ℂ) (G : E → X → ℂ) (ha : 0 < a) (v : Wave X) :
    ‖shaft f G ha v‖^2 ≤ ‖v‖^2/a := by
  have hv := Receiver.limited (singleton f) G ha v
  rw [Fintype.sum_unique,one_div,inv_mul_eq_div] at hv
  exact hv

theorem arm_mass {B : J → X → ℂ} {G : E → X → ℂ}
    (h : Included B G) (f : X → ℂ) (ha : 0 < a) (v : Wave X) :
    localMass B (shaft f G ha v) ≤ ‖v‖^2 := by
  have hv := Receiver.mixed (singleton f) G ha v
  rw [Fintype.sum_unique,Fintype.sum_unique] at hv
  exact (h _).trans ((le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans hv)

theorem arm_gate (f : X → ℂ) (G : E → X → ℂ) (ha : 0 < a) :
    raise f ∘ₗ shaft f G ha = Valve.gate (singleton f) G ha := by
  apply LinearMap.ext
  intro v
  rw [Valve.gate,LinearMap.comp_apply,LinearMap.comp_apply,occ_apply,Fintype.sum_unique]
  rfl

omit [Nonempty I] in
theorem arm_sum (F₁ : Site L → Space I (Site L) → ℂ)
    (G : Site L → E → Space I (Site L) → ℂ) (ha : 0 < a)
    (hu : ∀ y, ∑ j, ‖u₀ j y‖^2 ≤ b) (y : Site L) :
    ∑ j, ‖shaft (F₁ y) (G y) ha (u₀ j y)‖^2 ≤ b/a := by
  exact (sum_le_sum (fun j _ => arm_norm (F₁ y) (G y) ha (u₀ j y))).trans
    ((le_of_eq (sum_div ..).symm).trans (div_le_div_of_nonneg_right (hu y) ha.le))

theorem weighted (hd : 1 < d) (i : I) (h : Admissible r W)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ b)
    (F₁ : Site L → Space I (Site L) → ℂ)
    (hG : ∀ y, Included (Guard.list β (Cloud.M W y) (Axial.field d i g)) (G y))
    (hu : ∀ y, ∑ j, ‖u₀ j y‖^2 ≤ b) (x : Site L) :
    (∑ j, ‖∑ y, (𝓚 x y:ℂ) • raise (Axial.field d i g y)
        (shaft (F₁ y) (G y) ha (u₀ j y))‖^2) ≤
      (Mirror.fee I d*(96*r*t*4000000)/a+4000000^3/β^2)*b :=
  created hd i h ht htr ht' hl hg he hβ ha hb (arm_sum F₁ G ha hu)
    (fun y => (sum_le_sum (fun j _ => arm_mass (hG y) (F₁ y) ha (u₀ j y))).trans (hu y)) x

variable {f₀ z₀ : X → ℂ} {G₀ : E → X → ℂ}

theorem arm_down (ha : 0 < a) (hf : overlap z₀ f₀ = 0)
    (hg : ∀ i, overlap z₀ (G₀ i) = 0) (v : Wave X) :
    lower z₀ (shaft f₀ G₀ ha v) = shaft f₀ G₀ ha (lower z₀ v) := by
  have hj : ∀ i, overlap z₀ (Guard.join (singleton f₀) G₀ i) = 0 := by
    rintro (i|i)
    · exact hf
    exact hg i
  simp only [shaft,arm,LinearMap.comp_apply,lower_comm z₀,resolve_comm _ _ ha hj]

theorem arm_up (ha : 0 < a) (hf : overlap z₀ f₀ = 0)
    (hg : ∀ i, overlap z₀ (G₀ i) = 0) (v : Wave X) :
    raise z₀ (shaft f₀ G₀ ha v) = shaft f₀ G₀ ha (raise z₀ v) := by
  have hj : ∀ i, overlap z₀ (Guard.join (singleton f₀) G₀ i) = 0 := by
    rintro (i|i)
    · exact hf
    exact hg i
  simp only [shaft,arm,LinearMap.comp_apply,←raise_resolve _ ha hj,
    lower_raise,singleton,Record.orth_rev hf,zero_smul,add_zero]

end Escort
end Moat
