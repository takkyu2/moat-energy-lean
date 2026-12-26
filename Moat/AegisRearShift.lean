module

public import Moat.AegisDrift
public import Moat.AegisPhysical

/-! # Two moments of the spatially guarded rear bank at separate centers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Cloud Moat.Pane Moat.Mirror Moat.Spectral Moat.Receiver Moat.LocalTest
variable {L : ℕ} [NeZero L] {S : Finset (Site L)}
  {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {i o j l m n : I} {a b c r d s θ t u : ℝ} {ψ : Wave (Site L)}
  {P : Bool × K → Site L → ℝ} {Q : Bool → J → Site L → ℝ}
  {e : E → Site L → ℝ} {f : Site L → ℝ}
  {G : Site L → Space I (Site L) → ℂ}
local notation "𝑉" => volume L

variable [Nonempty I]

variable {Z : Finset (Site L)}
theorem rear_shift (hr : 1 < r) (hp : Colors i o j l m n)
    (ht : fee I r * (area f/𝑉) ≤ c) (hd : 0 < d) (hz : Frame u Z)
    (hl : 128/(u*L) ≤ d)
    (ha : 0 < a) (hc : 0 < c) (s : ℝ) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (S : Finset (Site L))
    (ψ : Wave (Site L)) (x y : Site L) :
    let V := rear d r s i o j l m n P e Q f S ha hc
    let R := localMass (crop d x (main I r S)) (record I r ψ)
    (‖brick Z x y‖^4)^2*(∑ k, localMass (crop d x (main I r S)) (V y k (record I r ψ))) ≤
      1/a*R ∧
    (‖brick Z x y‖^4)^2*(∑ k, Guard.twice (crop d x (main I r S)) (V y k (record I r ψ))) ≤
      16*((2+2*(fee I r/2)^2)/a*R) := by
  have hF (y : Site L) : Apart (twin r m n S) (port r i P y) :=
    fun _ _ => twin_apart hp.mi hp.ni r S _ _
  have hG (y : Site L) : Apart (twin r m n S) (extra r o j s e (bothAxes Q) y) := by
    rintro z (k|k)
    · exact twin_apart hp.mo hp.no r S _ _
    change overlap _ (Guard.scale s (port r j (bothAxes Q) y k)) = 0
    rw [right_scale,port,twin_apart hp.mj hp.nj,mul_zero]
  have hf (y : Site L) : Apart (main I r S) (port r i P y) :=
    fun z _ => main_outside r S z _ _
  have hg (y : Site L) : Apart (main I r S) (extra r o j s e (bothAxes Q) y) := by
    rintro z (k|k)
    · exact main_outside r S z _ _
    change overlap _ (Guard.scale s (port r j (bothAxes Q) y k)) = 0
    rw [right_scale,port,main_outside r S z,mul_zero]
  have hq : Apart (main I r S) (twin r m n S) :=
    fun z w => twin_hidden r m n S w _ (main_outside r S z)
  have hu (y z : Site L) := (idle_start r l f hc y) _ (main_outside (I:=I) r S z)
  have hv (y z : Site L) (v : Wave (Space I (Site L))) :
      Moat.lower (twin r m n S z) (start r l f hc y v) =
        start r l f hc y (Moat.lower (twin r m n S z) v) :=
    Record.seed_free hc (twin_apart hp.ml hp.nl r S z (packet f y)) v
  have hb (y : Site L) (v : Wave (Space I (Site L))) :
      ‖start r l f hc y v‖^2 ≤ ‖v‖^2 :=
    Record.seed_bound (seed_size hr ht l y) hc v
  exact drift (twin_gram hr hp.mn S) hF hG hf hg hq hu hv hb ha hd hz hl
    (record I r ψ) (fun z => joint hr m n S z ψ) x y

end Aegis
end Moat
