module

public import Moat.ShearLimit

/-! # The uniform coefficient for a small horizontal tip and a far arc
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio

open Ascent
variable {w C : ℝ}


theorem uniform (hα : 0 < α) (hC : 1 < C) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℝ in atTop, ∀ x, Zone x w → ∀ L [NeZero L],
      step L ≤ η * Ascent.inner x w → ∀ k l : Site L,
      height k ≤ η * Ascent.inner x w → height l ≤ η * Ascent.inner x w →
      |s k.2| ≤ η → |Chords.c k.1| ≤ η → α ≤ |s l.2| →
      pairSum (Ascent.inner x w) (k+l) ≤ C*w^4 / (2*π * |s l.2|) := by
  obtain ⟨e,he,he',hc⟩ := choose hC
  let B := 10^8 / α
  have hb : 0 < B := by unfold B; positivity
  let T := min (e/B^2) (α^2/10^8)
  have ht : 0 < T := by unfold T;positivity
  let η := min (min e (e/B)) (α/4)
  have hη : 0 < η := by unfold η;positivity
  have hηe : η ≤ e := (min_le_left _ _).trans (min_le_left ..)
  have hηb : η * B ≤ e :=
    (le_div_iff₀ hb).mp ((min_le_left _ _).trans (min_le_right ..))
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (11:ℝ),eventually_price (a:=1) ht,
    eventually_price (a:=2*π*(1/T^2)) (sub_pos.mpr hc)] with w hw h₁ h₂ x hx L inst hs k l hk hl hu hv hr
  have hd := inner_pos hx
  have hT : Ascent.inner x w ≤ T := by
    simpa only [one_mul,Ascent.inner] using hx.gain₂ zero_le_one h₁ (by decide : 22 < 100)
  have hm := mul_le_mul_of_nonneg_right hηe hd.le
  have hr' := hα.trans_le hr
  refine (pair hd hT he.le he' (hs.trans hm)
    (B:=B) ((le_div_iff₀' (by positivity : 0 < B^2)).mp (min_le_left ..))
    (hk.trans hm) (hl.trans hm) ((mul_le_mul_of_nonneg_right hu hb.le).trans hηb)
    ((mul_le_mul_of_nonneg_right hv hb.le).trans hηb) hr' ?_ ?_ ?_
    (hx.square (by decide : 22 ≤ 100))).trans (leading hx hw he.le hr' (s_range _) hc h₂)
  · exact ((le_div_iff₀' (by norm_num : (0:ℝ) < 10^8)).mp
      (show T ≤ α^2/10^8 from min_le_right ..)).trans (pow_le_pow_left₀ hα.le hr 2)
  · exact (le_of_eq (div_mul_cancel₀ ((10:ℝ)^8) hα.ne').symm).trans
      (mul_le_mul_of_nonneg_left hr hb.le)
  · exact hu.trans ((min_le_right ..).trans (by gcongr))

end Shear
end Moat
