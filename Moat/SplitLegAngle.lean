module

public import Moat.PollenSupport

/-! # The relative positions of three low legs at total tip momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SplitLeg
open Contour Chords Bristle
open Offset hiding value
variable {L : ℕ} [NeZero L] {Q i j p q k l : Site L} {H a w t r ρ : ℝ}
    {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝕄" => TripleSquare.weight Q (Tiles.mass w)
set_option exponentiation.threshold 5000
theorem opposite (hL : 4 ∣ L) (ha : 0 < a) (hh : 0 < H) (hg : H ≤ (a/2)^2)
    (hs : 10^46*(H/(a/2)) < a/2)
    (hq : a/2 ≤ axis q) (hk : a/2 ≤ axis (𝑺-q-p))
    (hp' : height p ≤ H) (hq' : height q ≤ H) (hk' : height (𝑺-q-p) ≤ H) :
    gap (𝑺-q-p) (-q) ≤ 10^46*(H/(a/2)) := by
  have hr := (half_pos ha).trans_le hq
  have he : 𝑺-q-p ∈ PairLog.strip (𝑺+ -q) H H :=
    mem_filter.mpr ⟨mem_univ _,hk',by rw [show 𝑺+ -q-(𝑺-q-p) = p by abel];exact hp'⟩
  have hd := hg.trans (pow_le_pow_left₀ (half_pos ha).le hq 2)
  have hv : |Chords.s 𝑺.2| ≤ axis q/4 := by
    change axis 𝑺 ≤ _
    rw [show axis 𝑺 = 0 from tip_jac hL];positivity
  have hz := tip_height hL
  have ht := PairLog.windows hr hh le_rfl (hz.le.trans hh.le)
    ((height_neg q).le.trans hq') (hz.le.trans (sq_nonneg _))
    ((height_neg q).le.trans (hq'.trans hd)) hv (negative q) he
  obtain ⟨k,hl,hm⟩ := mem_biUnion.mp ht
  have hw := (mem_filter.mp hm).2.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hh.le (half_pos ha) hq)
      (by positivity))
  have hx (hf : axis k = 0) := hs.not_ge ((hk.trans (axis_gap hf _)).trans hw)
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · exact False.elim (hx (tip_jac hL))
  · exact hw
  exact False.elim (hx ((negative 𝑺).trans (tip_jac hL)))

theorem near_tip (hL : 4 ∣ L) (ha : 0 < a) (hh : 0 < H) (hg : H ≤ (a/2)^2)
    (hs : 10^46*(H/(a/2)) < a/2)
    (hq : a/2 ≤ axis q) (hk : a/2 ≤ axis (𝑺-p-q))
    (hp' : height p ≤ H) (hq' : height q ≤ H) (hk' : height (𝑺-p-q) ≤ H) :
    gap (p-𝑺) 0 ≤ 2*(10^46*(H/(a/2))) := by
  have hz : 𝑺-p-q = 𝑺-q-p := by abel
  rw [hz] at hk hk'
  have he := outgoing_gap q (p-𝑺)
  rw [show other q (p-𝑺) = 𝑺-q-p by unfold other;abel] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (opposite hL ha hh hg hs hq hk hp' hq' hk') (by norm_num))

end SplitLeg
end Moat
