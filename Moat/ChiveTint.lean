module

public import Moat.ChiveControl

/-! # Stability under phases and the lattice dispersion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chive
variable {X Y I J E : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [Fintype I] [Fintype J]
    {B D d : ℝ} {n : ℕ} {A C : X × Y → I → ℂ} {S : X × Y → Prop}
set_option maxHeartbeats 750000
def tint (f : X × Y → ℂ) (A : (X × Y → I → ℂ)) : (X × Y → I → ℂ) :=
  fun w i => f w*A w i

def UnitStep (S : X × Y → Prop) (d : ℝ) (f : X × Y → ℂ) :=
  (∀ w, ‖f w‖ = 1) ∧ ∀ v, S v → ∃ c : ℂ, ‖c‖ ≤ 1 ∧
    ∀ w, ((1/d:ℝ):ℂ)*(f w-f (w-v)) = f w*c

theorem Control.tint (h : Control S d B n A) {f : X × Y → ℂ} (hf : UnitStep S d f) :
    Control S d (4^n*B) n (Chive.tint f A) := by
  induction n generalizing A B with
  | zero =>
    rw [Control]
    simp only [pow_zero,one_mul]
    exact fun k => (h.bound k).tint (f:=fun u => f (k,u)) (fun _ => (hf.1 _).le)
  | succ n ih =>
    rw [Control]
    have hb := h.nonneg
    refine ⟨(ih h.down).mono ?_,fun v hv => ?_⟩
    · rw [pow_succ]
      linarith only [show 0 ≤ 4^n*B by positivity]
    obtain ⟨c,hc,he⟩ := hf.2 v hv
    let W := fun w i => delta d v A w i+c*Chive.move v A w i
    have hw : delta d v (Chive.tint f A) = Chive.tint f W := by
      funext w i
      unfold W delta Chive.tint Chive.move
      linear_combination he w * A (w-v) i
    rw [hw]
    refine (ih ((h.diff hv).add ((h.down.move v).scale hc))).mono ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem regular_sign (h : Control S d B n A) {f : X × Y → ℂ} (hf : UnitStep S d f) :
    Control S d (4^n*B) n (fun w i => conj (f w)*A w i) := by
  refine h.tint (f:=fun w => conj (f w)) ⟨fun w => by rw [Complex.norm_conj,hf.1],?_⟩
  intro v hv
  obtain ⟨c,hc,he⟩ := hf.2 v hv
  refine ⟨conj c,by simpa using hc,fun w => ?_⟩
  simpa only [map_mul,map_sub,Complex.conj_ofReal] using congrArg (conj : ℂ → ℂ) (he w)

theorem regular_axis (h : Control S d B n A) {f : X × Y → ℂ} (hf : UnitStep S d f) :
    Control S d (4*(4^n*B)) n (fun w i => (f w+conj (f w))*A w i) := by
  simp only [add_mul]
  exact ((h.tint hf).add (regular_sign h hf)).mono (by linarith)

end Chive
end Moat
