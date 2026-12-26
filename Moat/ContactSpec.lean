module

public import Moat.MKSpec

/-! # Sequential thermodynamic and dilute limits of finite-volume ground-state contacts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Contact

abbrev Box := ℕ+ × ℕ
abbrev Index := ℝ × Box
abbrev Coupling := {u : ℝ // 0 < u}

def rep (u : Coupling) : Repulsion := .finite u.val u.property

def boxes (n : ℝ) : Filter Box :=
  comap (fun b : Box => (b.1.val,density b.1.val b.2)) (atTop ×ˢ 𝓝 n)

/-- The box is taken to infinity at each fixed strictly positive n.
The size from which a bound holds may depend on n. -/
def dilute : Filter Index := (𝓝[>] (0:ℝ)).bind fun n => (boxes n).map (Prod.mk n)

abbrev Ground (u : Coupling) (b : Box) :=
  {ψ : Wave (Site b.1.val) // State (rep u) b.2 ψ ∧
    ground (rep u) b.1.val b.2 = form (rep u) ψ}

/-- A choice is allowed to depend on the fixed density as well as on the box.
The specifications quantify over *all* such choices. -/
abbrev Family (u : Coupling) := (p : Index) → Ground u p.2

def sitePairs {u : Coupling} (s : Family u) (p : Index) :=
  pairs (s p).val / volume p.2.1.val

def scale (n : ℝ) := diluteScale n / ell n

def response {u : Coupling} (s : Family u) (p : Index) := sitePairs s p / scale p.1

def value (u : Repulsion) (p : Index) := box u p.2.1.val p.2.2

def gap (u v : Repulsion) (p : Index) := (value v p - value u p) / scale p.1

end Contact

namespace Spec
open Contact

def AF3 : Prop := ∀ (u : Coupling) (s : Family u),
  Tendsto (response s) dilute (𝓝 (contactD / (u.val)^2))

def FiniteAF14 : Prop := ∀ u v : Coupling, AF14 1 (rep u) (rep v)

end Spec
end Moat
