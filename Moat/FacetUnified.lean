module

public import Moat.FacetHigh

/-! # A joint detector estimate uniform through the radial transition
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}
variable {m n : ℕ} {G : ℕ → ℝ}
open Moat.Crest

theorem unified (f : Balance d p b h a) (hσ : σ^2 = 1) (hψ : State rep N ψ) (hM : Free M)
    (hG : Angles L σ p b G) (hm : Slant.FitsWidth L h m) (hn : Slant.FitsWidth L a n)
    (hz : Padded h Z) (hL : 1 ≤ h*L) (hN : (N:ℝ) ≤ h*𝑉) (j : ℕ) (hj : 4^j*h ≤ 12) :
    Charged (detector ψ M σ p Z (fun g => Slant.box L (G g) m n)) ψ (shell L (4^j*h))
      (budget L N j d p a*(4^j*h)) := by
  have ht := f.hh
  have hs := f.scales hσ
  have he : h ≤ 4^j*h := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  rcases le_total (4^j*h) b with htb|hbt
  · have hl := hL.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    have hv := hN.trans (mul_le_mul_of_nonneg_right he (volume_pos L).le)
    refine (low hs hψ hM hG hm hn hz f.start.le f.ap f.ab f.hdp j htb hl hv).increase ?_
    refine (mul_le_mul_of_nonneg_left (f.low_price (by positivity) htb L N) (by positivity)).trans ?_
    have hp := per_pos L N f.hd f.hp f.ha
    rw [budget]
    linarith only [mul_nonneg (show 0 ≤ ((j:ℝ)+2)*(4^j*h) from
      mul_nonneg (by positivity) (ht.le.trans he)) hp]
  exact (high hs hψ hM hG hm hn hz f.ha' f.thin j hj (f.half.trans hbt) hL hN).increase
    (f.high_price hbt L N j)

theorem budget_mono (f : Balance d p b h a) (L N : ℕ) {i j : ℕ} (hi : i ≤ j) :
    budget L N i d p a ≤ budget L N j d p a := by
  have hp := per_pos L N f.hd f.hp f.ha
  unfold budget
  gcongr

end Facet
end Moat
