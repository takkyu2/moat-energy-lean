module

public import Moat.TariffBudget

/-! # Axial and remote angular masks with absolute derivative bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace EdgeMask
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Cloud
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}

def tip (d : ℝ) (o : Bool) (k : Site L) := near d (turn o k)
def away (d : ℝ) (o : Bool) (k : Site L) := 1-tip d o k
def remote (d : ℝ) (k : Site L) := away d false k * away d true k

omit [NeZero L] in
theorem tip_unit (d : ℝ) (o : Bool) : UnitMask (tip (L:=L) d o) :=
  fun _ => near_range ..

omit [NeZero L] in
theorem away_unit (d : ℝ) (o : Bool) : UnitMask (away (L:=L) d o) :=
  fun k => ⟨sub_nonneg.mpr (tip_unit d o k).2,sub_le_self _ (tip_unit d o k).1⟩

omit [NeZero L] in
theorem unit_mul (hf : UnitMask f) (hm : UnitMask m) :
    UnitMask (fun k => f k*m k) :=
  fun k => ⟨mul_nonneg (hf k).1 (hm k).1,(mul_le_of_le_one_left (hm k).1 (hf k).2).trans (hm k).2⟩

omit [NeZero L] in
theorem remote_unit (α : ℝ) : UnitMask (remote (L:=L) α) :=
  unit_mul (away_unit α false) (away_unit α true)

omit [NeZero L] in
theorem tip_core (hd : 0 < d) (h : jac o k ≤ d) : tip d o k = 1 :=
  shade_core hd h

omit [NeZero L] in
theorem tip_off (hd : 0 < d) (h : 2*d ≤ jac o k) : tip d o k = 0 :=
  shade_off hd h

omit [NeZero L] in
theorem remote_core (hd : 0 < d) (h : ∀ o, 2*d ≤ jac o k) : remote d k = 1 := by
  simp [remote,away,tip_off hd (h false),tip_off hd (h true)]

omit [NeZero L] in
theorem remote_live (hα : 0 < α) (hk : remote α k ≠ 0) : ∀ o, α ≤ jac o k := by
  intro b
  by_contra! hh
  apply hk
  cases b <;> simp [remote,away,tip_core hα hh.le]

omit [NeZero L] in
theorem tip_lip (hd : 0 < d) (hd' : d ≤ α) (o : Bool) (k q : Site L) :
    |tip α o k-tip α o q| ≤ 10*gap k q/d := by
  rw [←turn_gap o]
  exact (Pane.tame_near L hd hd').2.2 _ _

omit [NeZero L] in
theorem tip_cross (α : ℝ) (o : Bool) (k : Site L) :
    tip α o (k+ex L+ey L)-tip α o (k+ex L)-(tip α o (k+ey L)-tip α o k) = 0 := by
  cases o <;> simp [tip,near,ex,ey,turn,Side.turn]

omit [NeZero L] in
theorem tip_smooth (hd : 0 < d) (ha : d ≤ α) (o : Bool) :
    Jet.Smooth d 10 (fun _ => True) (tip (L:=L) α o) := by
  refine ⟨by norm_num,fun k _ => ?_,fun k q _ _ => tip_lip hd ha o k q,fun k _ => ?_⟩
  · rw [abs_of_nonneg (tip_unit _ _ k).1]
    exact (tip_unit _ _ k).2.trans (by norm_num)
  · rw [tip_cross,abs_zero]
    positivity

omit [NeZero L] in
theorem away_smooth (hd : 0 < d) (ha : d ≤ α) (o : Bool) :
    Jet.Smooth d 10 (fun _ => True) (away (L:=L) α o) := by
  refine ⟨by norm_num,fun k _ => ?_,fun k q _ _ => ?_,fun k _ => ?_⟩
  · rw [abs_of_nonneg (away_unit _ _ k).1]
    exact (away_unit _ _ k).2.trans (by norm_num)
  · rw [away,away,sub_sub_sub_cancel_left,abs_sub_comm]
    exact tip_lip hd ha o k q
  · unfold away
    rw [show 1-tip α o (k+ex L+ey L)-(1-tip α o (k+ex L))-
        (1-tip α o (k+ey L)-(1-tip α o k)) = 0 by linarith only [tip_cross α o k],abs_zero]
    positivity

theorem remote_smooth (hd : 0 < d) (ha : d ≤ α) :
    Jet.Smooth d (1024*10*10) (fun _ => True) (remote (L:=L) α) :=
  (away_smooth hd ha false).mul (away_smooth hd ha true) hd

end EdgeMask
end Moat
