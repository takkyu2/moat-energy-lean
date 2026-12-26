module

public import Moat.AegisResponse

/-! # First and second tests in one common guarded occupation denominator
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

variable [Nonempty I] {ha : 0 < a} {hc : 0 < c}
local notation "𝒟" => reserve d a r s o j m n e Q S
local notation "𝒫" => port r i P
local notation "𝑯" => main I r S
local notation "𝑸" => twin r m n S
local notation "𝔼" => extra r o j s e (bothAxes Q)

structure Colors (i o j l m n : I) : Prop extends Palette i o j l where
  mi : m ≠ i
  ni : n ≠ i
  mo : m ≠ o
  no : n ≠ o
  mj : m ≠ j
  nj : n ≠ j
  ml : m ≠ l
  nl : n ≠ l
  mn : m ≠ n

theorem six : Colors (0 : Fin 6) 1 2 3 4 5 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide⟩

def base (d r s : ℝ) (i o j l m n : I) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (f : Site L → ℝ)
    (S : Finset (Site L)) (ha : 0 < a) (hc : 0 < c) (y : Site L) :=
  resolve (Guard.join (port r i P y) (reserve d a r s o j m n e Q S y)) ha ∘ₗ
    start r l f hc y

def front (d r s : ℝ) (i o j l m n : I) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (f : Site L → ℝ)
    (S : Finset (Site L)) (ha : 0 < a) (hc : 0 < c) :=
  view r i P (base d r s i o j l m n P e Q f S ha hc)

def rear (d r s : ℝ) (i o j l m n : I) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (f : Site L → ℝ)
    (S : Finset (Site L)) (ha : 0 < a) (hc : 0 < c) :=
  sampler d (port r i P) (extra r o j s e (bothAxes Q)) (twin r m n S) ha (start r l f hc)

omit [Nonempty I] in
theorem reserve_hidden (d a r s : ℝ) (o j m n : I) (e : E → Site L → ℝ)
    (Q : Bool → J → Site L → ℝ) (S : Finset (Site L)) (y : Site L) :
    ∀ k, hidden r (reserve d a r s o j m n e Q S y k) := by
  rintro ((k|k)|z)
  · exact port_hidden r o e y k
  · exact (port_hidden r j (bothAxes Q) y k).scale s
  exact ((twin_hidden r m n S z).scale _).scale _

omit [Nonempty I] in
theorem base_idle (d r s : ℝ) (i o j l m n : I) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (f : Site L → ℝ)
    (S : Finset (Site L)) (ha : 0 < a) (hc : 0 < c) (y : Site L) :
    idle r (base d r s i o j l m n P e Q f S ha hc y) := by
  refine idle.comp (idle_resolve ?_ ha) (idle_start r l f hc y)
  rintro (k|k)
  · exact port_hidden _ _ _ _ _
  exact reserve_hidden d a r s o j m n e Q S y k

omit [Nonempty I] in
theorem idle_both (d r s : ℝ) (i o j l m n : I) (P : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (f : Site L → ℝ)
    (S : Finset (Site L)) (ha : 0 < a) (hc : 0 < c) :
    (∀ v y, idle r (front d r s i o j l m n P e Q f S ha hc v y)) ∧
    (∀ y k, idle r (rear d r s i o j l m n P e Q f S ha hc y k)) := by
  have hh := base_idle d r s i o j l m n P e Q f S ha hc
  exact ⟨fun v y => (idle_occ (port_hidden r i (groups P v) y)).comp (hh y),
    fun y k => (idle_low r (port r i P y k)).comp (hh y)⟩

end Aegis
end Moat
