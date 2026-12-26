module

public import Moat.FennelGate
public import Moat.DahliaBend

/-! # Charging the inverse physical dispersion to the displacement density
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

local notation "𝓜" => (prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.PairLog
local notation "𝒜" => (1/(2*C))
local notation "𝒫" => (Dahlia.price (1/(2*C)))
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝑩" => (R*w)
local notation "𝛎" => (Dahlia.density w)

def penalty (C R : ℝ) := (1+Dahlia.price (1/(2*C)))^2 * (20*R*C)^2 * 2

theorem price (hC : 1 ≤ C) (hR : 1 ≤ R) (hw : 0 < w)
    (hu : w/(2*C) ≤ height u) (hz : gap z 0 ≤ 𝒫*(10*𝑩+height v) ∨ gap z 0 ≤ 𝑩)
    (σ : ℝ) (k : 𝑲) :
    propagator σ k u v ≤ penalty C R * 𝑽 * 𝛎 z := by
  have hc := zero_lt_one.trans_le hC
  have hr := zero_lt_one.trans_le hR
  have hp := Dahlia.price_pos (by positivity : 0 < 𝒜)
  have hv := volume_pos L
  have h₁ := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hu
  have h₂ : 10*𝑩 + height v ≤ (20*R*C)*(height u+height v) := by
    have h₃ := mul_le_mul_of_nonneg_left hC hr.le
    have h₄ := le_mul_of_one_le_left (height_nonneg v)
      (by linarith only [h₃,hR] : 1 ≤ 20*R*C)
    linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,h₄]
  have hv₁ := height_nonneg v
  have hu₁ := height_nonneg u
  have h₃ : w ≤ 𝑩 := le_mul_of_one_le_left hw.le hR
  have h₄ : 10*𝑩+height v ≤ (1+𝒫)*(10*𝑩+height v) :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hp.le)
  have h₅ : max w (gap z 0) ≤ (1+𝒫)*((20*R*C)*(height u+height v)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+𝒫))
    refine max_le (by linarith only [h₃,h₄,hv₁,hw]) ?_
    rcases hz with hz|hz
    · linarith only [hz,hv₁,h₃,hw]
    linarith only [hz,h₄,hv₁,h₃,hw]
  have h₆ : 0 < max (σ^2) (sumSq k u v) := by
    have hh : 0 < height u := (by positivity : 0 < w/(2*C)).trans_le hu
    exact lt_of_lt_of_le (by unfold sumSq; positivity) (le_max_right ..)
  have h₇ : 0 < max (w^2) (gap z 0^2) := (by positivity : 0 < w^2).trans_le (le_max_left ..)
  rw [propagator,Dahlia.density,Dahlia.weight,inv_eq_one_div,inv_eq_one_div]
  field_simp
  have hh : max (w^2) (gap z 0^2) ≤ ((1+𝒫)*((20*R*C)*(height u+height v)))^2 :=
    max_le (pow_le_pow_left₀ hw.le ((le_max_left ..).trans h₅) _)
      (pow_le_pow_left₀ (gap_nonneg ..) ((le_max_right ..).trans h₅) _)
  refine hh.trans ?_
  have hm := le_max_right (σ^2) (sumSq k u v)
  unfold sumSq at hm
  have he := show (height u+height v)^2 ≤ 2 * max (σ^2) (sumSq k u v) from by
    unfold sumSq
    linarith only [hm,sq_nonneg (height u-height v),sq_nonneg (height k)]
  rw [mul_pow,mul_pow (20*R*C),penalty]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg (20*R*C)))
    (sq_nonneg (1+𝒫))) ?_
  exact le_of_eq (by ring)

theorem forced (hC : 1 ≤ C) (hR : 2*C ≤ R) (hw : 0 < w)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hd : d ≤ e^2) (hd' : d ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hf : Dill.Zone C w θ o m k u)
    (hz : nearby 𝑺 𝑩 θ o z) (hg : gap z (u+v) ≤ w) (σ : ℝ) :
    propagator σ k u v ≤ penalty C R * 𝑽 * 𝛎 z := by
  have hr : 1 ≤ R := by linarith only [hC,hR]
  have hc := zero_lt_one.trans_le hC
  have hr' := zero_lt_one.trans_le hr
  have hu : height u ≤ 𝑩 := by
    linarith only [hf.top,mul_le_mul_of_nonneg_right hR hw.le]
  apply price hC hr hw hf.base _ σ
  exact hz.imp_left (Dahlia.forced (by positivity) hθ (by positivity) he ht hd hd' h₀ h₁
    hf.arc hu (hg.trans (le_mul_of_one_le_left hw.le hr)))

end Fennel
end Moat
