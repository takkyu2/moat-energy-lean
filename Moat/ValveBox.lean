module

public import Moat.ValveRecord

/-! # Realization of the spatial bound by three independent colors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

open Moat.Spectral Moat.Color Moat.Cloud
variable {L : ℕ} [NeZero L] {Z : Finset (Site L)} {r : ℝ}
    {p q : Site L → ℝ}

def band (j : Fin 3) (p : Site L → ℝ) (i : Site L) :=
  paint (flat (Fin 3)) j (packet p i)

def stain := split (flat (X:=Site L) (Fin 3))

theorem band_weight (j : Fin 3) (p : Site L → ℝ) (i : Site L) :
    weight (band j p i) ≤ 3*(area p/volume L) := by
  have he := flat_same (Fin 3) j (packet p i) (packet p i)
  rw [overlap_self,overlap_self,Fintype.card_fin] at he
  have hi : weight (band j p i) = 3*weight (packet p i) := by
    unfold band
    exact_mod_cast he
  rw [hi]
  exact mul_le_mul_of_nonneg_left (packet_weight ..) (by norm_num)

theorem band_mass (j : Fin 3) (p : Site L → ℝ) (v : Wave (Site L)) :
    localMass (band j p) (stain v) = mass v p := by
  rw [← packet_mass]
  simp only [localMass,band,stain,flat_erase,split_norm (flat_valid (Fin 3) (Site L))]

theorem band_modes (ha : 3*(area p/volume L) ≤ c) (q : Site L → ℝ) :
    Modes (band 0 p) (band 1 q) (band 2 p) c :=
  ⟨fun _ _ => different _ (by decide : (0:Fin 3) ≠ 1) _ _,
    fun _ _ => different _ (by decide : (2:Fin 3) ≠ 0) _ _,
    fun _ _ => different _ (by decide : (2:Fin 3) ≠ 1) _ _,
    fun _ => (band_weight ..).trans ha,fun _ => (band_weight ..).trans ha⟩

theorem box (hz : Admissible r Z) (hr : 0 < r) (ha : 0 < a)
    (hc : 0 < c) (ht : c ≤ a) (hf : 3*(area p/volume L) ≤ c)
    (q : Site L → ℝ) {v : Wave (Site L)} (hv : ‖v‖ = 1) :
    3*mass v p ≤ 4*signal (A Z) (band 0 p) (band 1 q) (band 2 p) ha hc (stain v)
        + volume L*(a+12*c) + 4*(4000000:ℝ)^4*mass v q ∧
    4*a*cost (A Z) (band 0 p) (band 1 q) (band 2 p) ha hc (stain v) ≤
        volume L*a + mass v p + mass v q := by
  have he (y : Site L) : lower (band 2 p y) (stain v) = lower (band 0 p y) (stain v) := by
    simp only [band,stain,flat_erase]
  have hm := band_modes hf q
  have hk := concrete hz hr
  have hu : ‖stain v‖ = 1 := (split_norm (flat_valid _ _) v).trans hv
  simpa only [hu,one_pow,mul_one,card_site,Nat.cast_pow,volume,band_mass] using
    And.intro (hm.capture hk ha hc ht he) (hm.payment hk.toKernel ha hc (stain v))

end Valve
end Moat
