module

public import Moat.SlantAverage

/-! # One tangential width throughout the horizontal telescoping sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Crest
variable {M : Family L (CenterIndex d) (CenterIndex d)}

def test (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ u : ℝ) (m n : ℕ) (S T : Finset (Site L)) :=
  rect (bundle ψ M (smear (box L u m n) (liftedMask L σ d))) S T

theorem step_cost (f : Setup d t p a u S T)
    (hψ : State rep N ψ) (hM : Free M) (hσ : σ^2 = 1)
    (hm : FitsWidth L r m) (hn : FitsWidth L a n) (hpa : p*a ≤ r) (hrt : r ≤ t) :
    |test ψ M σ u m n S T - test ψ M σ u (4*m) n S T| ≤ bill ψ T d a t*√(occ ψ S) := by
  rw [test,test,expand u _ hm.count hm.room hn.le,←rect_bundle_sub,←smear_sub]
  exact average f hψ hM hm hn hpa hrt _ fun l hl q hq =>
    Crest.lifted_average hσ f.hd f.hd' hm.pos.le hrt (mem_shell.mp hl)
      (mem_shell.mp hq) (by rw [cross_card hm.count hm.room];norm_num)
      (fun z hz => hm.cross_tiny hz)

omit [NeZero L] in
theorem FitsWidth.scale (hm : FitsWidth L h m) (j : ℕ) (hj : 4^j*h ≤ 1) :
    FitsWidth L (4^j*h) (4^j*m) := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact (ih (by linarith)).next hj

theorem ladder (f : Setup d t p a u S T)
    (hψ : State rep N ψ) (hM : Free M) (hσ : σ^2 = 1)
    (hm : FitsWidth L h m) (hn : FitsWidth L a n) (hpa : p*a ≤ h)
    (j : ℕ) (hj : 4^j*h ≤ t) :
    |test ψ M σ u m n S T - test ψ M σ u (4^j*m) n S T| ≤
      j*(bill ψ T d a t*√(occ ψ S)) := by
  have ht : t ≤ 1 := by nlinarith only [f.small,f.hd,f.hd']
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj ⊢
    have hc : 4^j*h ≤ t := by linarith [f.ht]
    have hx : h ≤ 4^j*h := le_mul_of_one_le_left hm.pos.le (one_le_pow₀ (by norm_num))
    refine (abs_sub_le _ (test ψ M σ u (4^j*m) n S T) _).trans
      ((add_le_add (ih hc) (step_cost f hψ hM hσ (hm.scale j (hc.trans ht)) hn
        (hpa.trans hx) hc)).trans_eq ?_)
    push_cast
    ring

end Slant
end Moat
