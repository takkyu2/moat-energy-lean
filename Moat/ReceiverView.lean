module

public import Moat.ReceiverApart

/-! # Two positive axis contributions and their common seeded denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}
variable {p₀ : Bool × K → Site L → ℝ} {g D₁ D₂ : ℝ}
open Moat.Valve
variable {f₁ : K → Site L → ℝ} {f₂ : H → Site L → ℝ}
variable {W₀ : Mirror.Test I L}

def seat (r : ℝ) (i o j : I) (s : ℝ) (p₀ : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ) (ha : 0 < a)
    (U : Mirror.Test I L) (y : Site L) :=
  resolve (join (port r i p₀ y) (extra r o j s e (bothAxes F) y)) ha ∘ₗ U y

def view (r : ℝ) (i : I) (p₀ : Bool × K → Site L → ℝ)
    (W₀ : Mirror.Test I L) (b : Bool) (y : Site L) :=
  LocalTest.occ (port r i (groups p₀ b) y) ∘ₗ W₀ y

def prime (r x z : ℝ) (i o j l : I) (p₀ : Bool × K → Site L → ℝ)
    (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (f : Site L → ℝ) (hx : 0 < x^4) (hg : 0 < g) :=
  view r i p₀ (seat r i o j (x*z) p₀ e F hx (start r l f hg))

omit [Nonempty I] in
theorem view_sum (r : ℝ) (i : I) (p₀ : Bool × K → Site L → ℝ)
    (W₀ : Mirror.Test I L) (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ b, view r i p₀ W₀ b y v = LocalTest.occ (port r i p₀ y) (W₀ y v) := by
  simp only [view,LinearMap.comp_apply,occ_apply,Fintype.sum_prod_type,port,groups]

theorem aligned (hr : 1 < r) (hp : disjoint p₀) (i : I)
    (W₀ : Mirror.Test I L) (y : Site L) (v : Wave (Space I (Site L))) :
    Ray.aligned (fun b => view r i p₀ W₀ b y v) :=
  Ray.axis_records (split_apart hr hp i y) (W₀ y v)

theorem axis_le (hr : 1 < r) (hp : disjoint p₀) (i : I)
    (W₀ : Mirror.Test I L) (b : Bool) (y : Site L) (v : Wave (Space I (Site L))) :
    ‖view r i p₀ W₀ b y v‖ ≤ ‖LocalTest.occ (port r i p₀ y) (W₀ y v)‖ := by
  rw [←view_sum]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←inner_norm_sq,←inner_norm_sq,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  have he := aligned hr hp i W₀ y v
  exact (single_le_sum (f:=fun c =>
    (⟪view r i p₀ W₀ b y v,view r i p₀ W₀ c y v⟫_ℂ).re) (fun c _ => he b c) (mem_univ b)).trans
    (single_le_sum (f:=fun c => ∑ d, (⟪view r i p₀ W₀ c y v,view r i p₀ W₀ d y v⟫_ℂ).re)
      (fun c _ => sum_nonneg fun d _ => he c d) (mem_univ b))

omit [Nonempty I] in
theorem prime_idle (r x z : ℝ) (i o j l : I)
    (p₀ : Bool × K → Site L → ℝ) (e : E → Site L → ℝ)
    (F : Bool → H → Site L → ℝ) (f : Site L → ℝ) (hx : 0 < x^4) (hg : 0 < g)
    (b : Bool) (y : Site L) : idle r (prime r x z i o j l p₀ e F f hx hg b y) := by
  refine (idle_occ (port_hidden r i (groups p₀ b) y)).comp (idle.comp (idle_resolve ?_ hx) (idle_start r l f hg y))
  rintro (k|k|k)
  · exact port_hidden _ _ _ _ _
  · exact port_hidden _ _ _ _ _
  exact (port_hidden _ _ _ _ _).scale _

end Receiver
end Moat
