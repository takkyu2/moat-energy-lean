module

public import Moat.FacetSeries

/-! # All adjacent groups at once, with an explicit sum over detector labels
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

def Angles (L : ℕ) [NeZero L] (σ p b : ℝ) (G : ℕ → ℝ) :=
  ∀ g, 0 ≤ G g ∧ G g ≤ 4 ∧ ∀ k ∈ part L σ p b g, Slant.Aligned (G g) p k

theorem choose_angles (L : ℕ) [NeZero L] (f : Scales σ d p b) :
    ∃ G, Angles L σ p b G := by
  choose G h using fun g => tangent L f (loc p g)
  exact ⟨G,h⟩

def together (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ p : ℝ) (W : ℕ → Finset (Site L)) : Square L :=
  fun k q => ∑ g ∈ groups p, Side.residual ψ (keep M (near p g)) σ (W g) k q

theorem together_rect (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ p : ℝ) (W : ℕ → Finset (Site L)) (S T : Finset (Site L)) :
    rect (together ψ M σ p W) S T =
      ∑ g ∈ groups p, rect (Side.residual ψ (keep M (near p g)) σ (W g)) S T := by
  unfold rect together
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]

theorem local_charge (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hG : Angles L σ p b G) (hm : Slant.FitsWidth L h m) (hn : Slant.FitsWidth L a n)
    (hpa : p*a ≤ h) (ha : a ≤ p) (hab : a ≤ b)
    (j : ℕ) (hj : 4^j*h ≤ b) (hL : 1 ≤ 4^j*h*L) (hN : (N:ℝ) ≤ 4^j*h*𝑉) :
    Charged (together ψ M σ p (fun g => Slant.box L (G g) m n)) ψ (shell L (4^j*h))
      ((j+2:ℝ)*localCost L N d a p (4^j*h)) := by
  intro S T hs ht
  have hh := hm.pos
  have hb := (le_mul_of_one_le_left hh.le (show (1:ℝ) ≤ 4^j from one_le_pow₀ (by norm_num))).trans hj
  have hp : p ≤ 1 := by linarith [f.hp']
  have he := add_bills hψ f.hp hp (show 0 < 4^j*h by positivity) σ b d a S T
  rw [together_rect,mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  obtain ⟨hu,hu',hx⟩ := hG g
  have hz (z : Site L) (hz : z ∈ Slant.box L (G g) m n) (l : Site L) :
      gap (l+z) l ≤ 4*b := (Slant.gap_le hm hn hu hu' hz l).trans (by linarith)
  rw [trim f (hs.trans (shell_mono L hj)) (ht.trans (shell_mono L hj)) hz]
  have hf : Slant.Setup d (4^j*h) p a (G g) (S ∩ part L σ p b g) (T ∩ part L σ p b g) :=
    ⟨f.hd,f.hd',by positivity,hL,by linarith only [hj,f.small,f.hb],hu,hu',f.hp,
      inter_subset_left.trans hs,inter_subset_left.trans ht,fun k hk => hx k (mem_inter.mp hk).2,ha⟩
  exact Slant.low j hf hψ (free hM _) f.hσ hm hn hpa hp f.hdp hN

end Facet
end Moat
