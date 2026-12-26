module

public import Moat.AegisSignal

/-! # Both normal-ordering moments of the actual two-creation source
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
local notation "𝒵" => pieces L u
local notation "𝒯" => Axial.clip (pieces L u) θ t
local notation "𝒢" => Axial.field r i (Axial.core (L:=L) θ t)
local notation "𝒜" => port r i (Axial.clip (pieces L u) θ t)

theorem main_local (hr : 1 < r) (S : Finset (Site L)) (ψ : Wave (Site L)) :
    localMass (main I r S) (record I r ψ) = Spectral.occ ψ (univ \ S) :=
  main_mass I hr S ψ

theorem rear_moments (hr : 1 < r) (hp : Colors i o j l m n)
    (ht : fee I r * (area f/𝑉) ≤ c) (hd : 0 < d) (hl : 1 ≤ d*L)
    (ha : 0 < a) (hc : 0 < c) (s : ℝ) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (S : Finset (Site L))
    (ψ : Wave (Site L)) :
    let V := rear d r s i o j l m n P e Q f S ha hc
    let R := (102*d*L)^2*Spectral.occ ψ (univ \ S)
    (∑ y, ∑ k, localMass (crop d y (main I r S)) (V y k (record I r ψ))) ≤ 1/a*R ∧
    (∑ y, ∑ k, Guard.twice (crop d y (main I r S)) (V y k (record I r ψ))) ≤
      (2+2*(fee I r/2)^2)/a*R := by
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
  have hh := spatial (twin_gram hr hp.mn S) hF hG hf hg hq hu hv hb ha hd hl
    (record I r ψ) (fun z => joint hr m n S z ψ)
  simp only [main_local hr] at hh
  exact hh

theorem front_moment (hr : 1 < r) (hp : Colors i o j l m n) (hP : disjoint P)
    (ht : fee I r * (area f/𝑉) ≤ c) (hd : 0 < d) (hl : 1 ≤ d*L)
    (ha : 0 < a) (hc : 0 < c) (s : ℝ) (e : E → Site L → ℝ)
    (Q : Bool → J → Site L → ℝ) (S : Finset (Site L)) (ψ : Wave (Site L)) (b : Bool) :
    let V := front d r s i o j l m n P e Q f S ha hc b
    (∑ y, localMass (crop d y (main I r S)) (V y (record I r ψ))) ≤
      (102*d*L)^2*Spectral.occ ψ (univ \ S) := by
  have hh := (idle_both d r s i o j l m n P e Q f S ha hc).1 b
  have he := simple (b:=1) (T:=front d r s i o j l m n P e Q f S ha hc b)
    (H:=main I r S) hd hl (fun y z => hh y _ (main_outside r S z))
    (fun y v => by
      rw [one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (bounded hr hp hP ht ha hc d s e Q S b y v) 2)
    zero_le_one (record I r ψ)
  rwa [one_mul,main_local hr] at he

end Aegis
end Moat
