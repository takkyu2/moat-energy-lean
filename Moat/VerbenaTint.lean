module

public import Moat.VerbenaAlgebra

/-! # Modulation by a lattice character on a four-leg symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {A C : Symbol L I} {D : ℝ}


def tint (f : Index L → ℂ) (A : Symbol L I) : Symbol L I :=
  fun w i => f w*A w i

def UnitStep (d : ℝ) (f : Index L → ℂ) :=
  (∀ w, ‖f w‖ = 1) ∧ ∀ v, Step v → ∃ c : ℂ, ‖c‖ ≤ 1 ∧
    ∀ w, ((1/d:ℝ):ℂ)*(f w-f (w-v)) = f w*c

theorem Regular.tint (h : Regular d B n A) {f : Index L → ℂ} (hf : UnitStep d f) :
    Regular d (4^n*B) n (Verbena.tint f A) := by
  induction n generalizing A B with
  | zero =>
    rw [Regular]
    intro k
    simpa only [Verbena.tint,norm_mul,hf.1,one_mul,pow_zero] using h.toQuota k
  | succ n ih =>
    rw [Regular]
    have hb := h.nonneg
    refine ⟨(ih h.down).mono ?_,fun v hv => ?_⟩
    · rw [pow_succ]
      linarith only [show 0 ≤ 4^n*B by positivity]
    obtain ⟨c,hc,he⟩ := hf.2 v hv
    let W := fun w i => delta d v A w i+c*Verbena.move v A w i
    have hw : delta d v (Verbena.tint f A) = Verbena.tint f W := by
      funext w i
      unfold W delta Verbena.tint Verbena.move
      linear_combination he w * A (w-v) i
    rw [hw]
    refine (ih ((h.diff hv).add ((h.down.move v).scale hc))).mono ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem regular_sign (h : Regular d B n A) {f : Index L → ℂ} (hf : UnitStep d f) :
    Regular d (4^n*B) n (fun w i => conj (f w)*A w i) := by
  refine h.tint (f:=fun w => conj (f w)) ⟨fun w => by rw [Complex.norm_conj,hf.1],?_⟩
  intro v hv
  obtain ⟨c,hc,he⟩ := hf.2 v hv
  refine ⟨conj c,by simpa using hc,fun w => ?_⟩
  simpa only [map_mul,map_sub,Complex.conj_ofReal] using congrArg (conj : ℂ → ℂ) (he w)

theorem regular_axis (h : Regular d B n A) {f : Index L → ℂ} (hf : UnitStep d f) :
    Regular d (4*(4^n*B)) n (fun w i => (f w+conj (f w))*A w i) := by
  simp only [add_mul]
  exact ((h.tint hf).add (regular_sign h hf)).mono (by linarith)

end Verbena
end Moat
