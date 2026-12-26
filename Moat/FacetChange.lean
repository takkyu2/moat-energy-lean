module

public import Moat.FacetSwitch
public import Moat.PrismNested

/-! # Sum the changes of shape before charging the common isotropic residual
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

theorem compare (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hG : Angles L σ p b G) (hm : Slant.FitsWidth L h m) (hn : Slant.FitsWidth L a n)
    (hz : Padded h Z) (ha : h ≤ a)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hat : 2*a ≤ t)
    (hs : S ⊆ shell L t) (ht' : T ⊆ shell L t) :
    |rect (detector ψ M σ p Z (fun g => Slant.box L (G g) m n)) S T -
      rect (Side.residual ψ M σ Z) S T| ≤
      (6/p*changeCost L N d h a t)*√(occ ψ S) := by
  rw [←constant ψ M σ f.hp Z,rect_test,rect_test,add_sub_add_left_eq_sub,together_rect,
    together_rect,←sum_sub_distrib]
  have he (g : ℕ) :
      |rect (Side.residual ψ (keep M (near p g)) σ (Slant.box L (G g) m n)) S T -
        rect (Side.residual ψ (keep M (near p g)) σ Z) S T| ≤
        2*changeCost L N d h a t * √(occ ψ S) := by
    obtain ⟨hu,hu',_⟩ := hG g
    have hh := change_both f hψ (free hM (near p g)) hm.pos hn.pos ht hL hat
      (square_shape hz hm.pos ha) (slant_shape hm hn ha hu hu') S T hs ht'
    rw [rect_bundle_sub] at hh
    rw [Side.residual,Side.residual,rect_bundle_sub,rect_bundle_sub,sub_sub_sub_cancel_left]
    exact hh
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun g _ => he g).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc := change_pos L N f.hd hm.pos hn.pos ht
  exact (mul_le_mul_of_nonneg_right (group_count f.hp (by linarith [f.hp']))
    (by positivity)).trans_eq (by ring)

def highCost (L N j : ℕ) (d h a p t : ℝ) :=
  Crest.charge L N d t (4*(j+1)*(p*√t/d)) (4*(j+1)) + 6/p*changeCost L N d h a t

theorem high (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hG : Angles L σ p b G) (hm : Slant.FitsWidth L h m) (hn : Slant.FitsWidth L a n)
    (hz : Padded h Z) (ha : h ≤ a) (hdp : 10000*d ≤ p^8)
    (j : ℕ) (hj : 4^j*h ≤ 12) (hat : 2*a ≤ 4^j*h) (hL : 1 ≤ h*L) (hN : (N:ℝ) ≤ h*𝑉) :
    Charged (detector ψ M σ p Z (fun g => Slant.box L (G g) m n)) ψ (shell L (4^j*h))
      (highCost L N j d h a p (4^j*h)) := by
  intro S T hs ht'
  have hh := hm.pos
  have hx : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hl := hL.trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  have h₁ := Prism.nested_charge hψ hM f.hp (by linarith [f.hp']) hdp f.hd f.hd' f.hσ
    hh hL hN hz j hj S T hs ht'
  have h₂ := compare f hψ hM hG hm hn hz ha (by positivity) hl hat hs ht'
  rw [highCost,add_mul,add_comm]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans h₂) |>.trans (add_le_add le_rfl h₁)

end Facet
end Moat
