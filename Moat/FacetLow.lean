module

public import Moat.FacetTest

/-! # A joint charge for every detector pair in the low shells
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

theorem low (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hG : Angles L σ p b G) (hm : Slant.FitsWidth L h m) (hn : Slant.FitsWidth L a n)
    (hz : Padded h Z) (hpa : p*a ≤ h) (ha : a ≤ p) (hab : a ≤ b) (hdp : d ≤ p^3)
    (j : ℕ) (hj : 4^j*h ≤ b) (hL : 1 ≤ 4^j*h*L) (hN : (N:ℝ) ≤ 4^j*h*𝑉) :
    Charged (detector ψ M σ p Z (fun g => Slant.box L (G g) m n)) ψ (shell L (4^j*h))
      (3*(j+2)*localCost L N d a p (4^j*h)) := by
  intro S T hs ht
  have hh := hm.pos
  have ha' := hpa.trans (le_mul_of_one_le_left hh.le (show (1:ℝ) ≤ 4^j from one_le_pow₀ (by norm_num)))
  have h₁ := (separated f hψ hM hh hz j (by linarith [f.limit]) hL hN).increase
    (mul_le_mul_of_nonneg_left (wide_le f hdp (by positivity) hn.pos ha' L N) (by positivity))
  have h₂ := local_charge f hψ hM hG hm hn hpa ha hab j hj hL hN
  rw [rect_test]
  exact (abs_add_le ..).trans ((add_le_add (h₁ S T hs ht) (h₂ S T hs ht)).trans_eq (by ring))

end Facet
end Moat
