module

public import Moat.FennelKernel
public import Moat.DillZone
public import Moat.DahliaResult

/-! # The displaced response is flat wherever the two profile factors meet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

local notation "𝒦" => (k+u+v)
local notation "𝓕" => (Dahlia.model b h o W Y)

theorem shift (hm : Law w μ) (hz : μ (p-z) ≠ 0) : gap z p ≤ w := by
  have he := Cloud.gap_back p (p-z)
  rw [sub_sub_cancel] at he
  linarith only [he,hm.short hz]

omit [NeZero L] in
theorem gate_one (hb : 0 < b) (hh : b ≤ h) (hg : gap z 0 ≤ b) :
    Dahlia.gate b h o z = 1 := by
  rw [Dahlia.gate,ite_eq_left (hg.trans hh),Aster.gain]
  apply Across.shade_core hb
  have ha : |s (turn o z).1-s (turn o 0).1| ≤ gap (turn o z) (turn o 0) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg _ _))
  rw [turn_gap,show turn o (0:𝑲) = 0 by cases o <;> rfl,
    show s (0:𝑲).1 = 0 by simp [s,angle],sub_zero] at ha
  exact ha.trans hg

theorem core (hμ : Law w μ) (hW : Frame (δ*w) W)
    (h₀ : w + 2*(9*(C*w)+14*(δ*w)) ≤ b)
    (hf : Dill.Zone C w θ o m k u)
    (hv : Axial.entry W m 𝒦 ≠ 0) (hz : μ (u+v-z) ≠ 0) : gap z 0 ≤ b := by
  have hg := Aperture.gap_sub 𝒦 k
  rw [show k+u+v-k=u+v by abel] at hg
  linarith only [h₀,hg,gap_tri 𝒦 m k,gap_comm m k,hf.near,Axial.live hW hv,
    shift hμ hz,gap_tri z (u+v) 0]

def nearby (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (z : 𝑲) :=
  Dahlia.live S b θ o z ∨ gap z 0 ≤ b

def prune (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (T : 𝑲 → 𝑲 → 𝑲 → E)
    (z K m : 𝑲) :=
  if nearby S b θ o z then T z K m else 0

theorem plain (hμ : Law w μ) (hW : Frame (δ*w) W)
    (h₀ : w + 2*(9*(C*w)+14*(δ*w)) ≤ b)
    (hb : 0 < b) (hh : b ≤ h) (hf : Dill.Zone C w θ o m k u)
    (hz : μ (u+v-z) ≠ 0) (S : Finset 𝑲) :
    prune S b θ o 𝓕 z 𝒦 m = (Axial.entry W m 𝒦:ℂ) • fourier Y 𝒦 := by
  by_cases hv : Axial.entry W m 𝒦 = 0
  · simp [prune,Dahlia.model,hv]
  have hg := core hμ hW h₀ hf hv hz
  rw [prune,ite_eq_left (show nearby S b θ o z from Or.inr hg),Dahlia.model,
    gate_one hb hh hg,Complex.ofReal_one,one_smul]

end Fennel
end Moat
