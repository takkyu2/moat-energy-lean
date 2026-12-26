module

public import Moat.ApertureCorners

/-! # Separate reproducing kernels for each test component with common absolute values
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Relay
open Moat.Dual Moat.Spectral Moat.Localized Moat.Aperture Moat.Chords Moat.Across

variable {L : ℕ} [NeZero L] {I J A X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype X]
    {D C r d t a b : ℝ} {v : Site L → I → Ink L}
    {M : Family L Unit I} {ψ : Wave (Site L)} {N : ℕ} {rep : Repulsion}
    {p f : I → Site L → ℝ} {g : Site L → ℝ}


variable {B : A → I → Module.End ℂ (Wave X)} {w : A → X → ℂ}
    {K : I → A → A → ℂ} {K₀ : A → A → ℂ}

def along (B : A → I → Module.End ℂ (Wave X)) (φ : Wave X) (i : I) :=
  fun x (_ : Unit) => B x i φ

theorem exchange_sum (hh : Safe B (fun x _ => w x)) (φ : Wave X)
    (hc : Coupling K₀ D) (hb : ∀ i x y, ‖K i x y‖ = ‖K₀ x y‖) :
    ∑ i, ∑ x, ∑ y, (K i x y *
      exchange (fun x (_ : Unit) => w x) (along B φ i) x y).re ≤
        D * ∑ y, ‖lower (w y) φ‖^2 := by
  let g : A → Unit → X → ℂ := fun x _ => w x
  have he (x y : A) :
      ∑ i, ‖lower (w y) (B x i φ)‖^2 ≤ ‖lower (w y) φ‖^2 := by
    refine (sum_congr rfl fun i _ => ?_).trans_le (hh.1 x _)
    rw [show lower (w y) (B x i φ) = B x i (lower (w y) φ) from hh.2 x i y i φ]
  rw [sum_comm]
  conv => lhs;arg 2;ext x;rw [sum_comm]
  refine le_trans (diagonal _ (fun x y => ‖K₀ x y‖ * ‖lower (w y) φ‖^2) ?_) ?_
  · intro x y
    rw [hc.1 y x,←mul_add,mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (he x y) (he y x)) (norm_nonneg _))
    rw [←sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have ha := exchange_bound g (along B φ i) x y (K i x y)
    simpa only [hb,g,along,Fintype.sum_unique] using ha
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (hc.2 y) (sq_nonneg _)

theorem normal (hh : Safe B (fun x _ => w x)) (φ : Wave X)
    (hc : Coupling K₀ D) (hb : ∀ i x y, ‖K i x y‖ = ‖K₀ x y‖) :
    ∑ i, energyForm (K i) (output (fun x (_ : Unit) => w x) (along B φ i)) ≤
      (∑ i, commForm (K i) (fun x (_ : Unit) => w x) (along B φ i)) +
        D * ∑ y, ‖lower (w y) φ‖^2 := by
  simp only [energyForm,output_inner,mul_add,Complex.add_re,sum_add_distrib,commForm]
  exact add_le_add le_rfl (exchange_sum hh φ hc hb)

end Relay
end Moat
