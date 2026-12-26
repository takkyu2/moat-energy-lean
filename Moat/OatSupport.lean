module

public import Moat.CuminResult

/-! # Simultaneous localization of the two measured legs and the shifted pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Oat
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m P z l j K p q : Site L} {o : Bool}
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

open Moat.Fennel Moat.PairLog
variable {Q : Site L → Site L × Axial.Label L → E}
    {U : Site L → Site L → Site L → E} {p₀ : ℝ}
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝜶" => (1/(2*C))
local notation "𝑩" => (R*w)
local notation "𝑻" => (16*(R*w))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

def AtTip (T θ : ℝ) (o : Bool) (j : 𝑲) :=
  height j ≤ T ∧ jac o j ≤ θ

def Remote (α T : ℝ) (u : 𝑲) :=
  height u ≤ T ∧ ∀ i, α ≤ jac i u

structure Place (α T θ : ℝ) (o : Bool) (k u P : 𝑲) : Prop where
  tip : AtTip T θ o k
  far : Remote α T u
  joint : AtTip T θ o (P+u)

theorem active {j : Axial.Label L} (hμ : Law w μ)
    (hw : 0 < w) (hθ : 0 < θ) (hb : w ≤ b) (ht : θ^2 ≤ b) (hd : w ≤ θ)
    (hh : Linen.shift μ (Aster.window Z b θ o) j p ≠ 0) :
    AtTip (16*b) (3*θ) o p := by
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hg := Fennel.shift hμ (left_ne_zero_of_mul hl)
  have hm : Aster.mask b θ o l ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hl)
  obtain ⟨_,ha,_,hh⟩ := Aster.active (hw.trans_le hb) hθ hm
  exact ⟨by linarith only [hh,change_g p l,gap_comm p l,hg,hw,ht,hb],
    by linarith only [ha,(perturb o l p).1,hg,gap_comm p l,hd]⟩

theorem used (hp : 𝓞 k u P ≠ 0) :
    (∃ m, F m k u ≠ 0) ∧ (∃ j, Linen.shift μ 𝑷 j (P+u) ≠ 0) := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hp
  constructor
  · exact ⟨m,fun h => hm (by simp [Fennel.coeff,h])⟩
  by_contra! h
  exact hm (by simp [Linen.combine,h])

theorem place (hC : 1 ≤ C) (hR : 2*C ≤ R) (hw : 0 < w) (hθ : 0 < θ)
    (ht : θ^2 ≤ 𝑩) (hd : w ≤ θ) (hμ : Law w μ)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hp : 𝓞 k u P ≠ 0) :
    Place 𝜶 𝑻 (3*θ) o k u P ∧ w/(16*C) ≤ height k ∧ w/(2*C) ≤ height u := by
  obtain ⟨⟨m,hm⟩,⟨j,hj⟩⟩ := used hp
  have hr := mul_le_mul_of_nonneg_right hR hw.le
  have hh := hf m k u hm
  have h₀ := le_mul_of_one_le_left hw.le hC
  exact ⟨⟨⟨by linarith only [hr,h₀,hw,hh.upper],by linarith only [hθ,hh.tip]⟩,
    ⟨by linarith only [hr,h₀,hw,hh.top],hh.arc⟩,active hμ hw hθ
      (by linarith only [hr,h₀,hw]) ht hd hj⟩,hh.lower,hh.base⟩

end Oat
end Moat
