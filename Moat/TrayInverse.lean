module

public import Moat.TrayEnergy
public import Moat.TrayReciprocal

/-! # Difference bounds for the reciprocal propagator on an active stencil
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

open Moat.Atlas
variable {ρ : Index L → Site L} {v : Index L}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))

def constant (n : ℕ) : ℝ := 20000*4^n

theorem energy (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hv : Reach n x v) (hl : σ^2 ≤ 𝒮 v) :
    At d (Sq (4*levelSq σ x)) n (dispersion last) x ∧
      At d (Sq (constant n * (levelSq σ x/8)^2)) n 𝒮 x := by
  have hh : σ^2 ≤ levelSq σ x := le_max_left _ _
  have ha : 0 ≤ levelSq σ x := (sq_nonneg _).trans hh
  have hst := step_pos L
  have he (f : Index L → Site L) (hf : Path f) (hm : ∀ y, height (f y)^2 ≤ 𝒮 y) :
      At d (Sq (4*levelSq σ x)) n (dispersion f) x := by
    apply band hd hs hf (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hσ 2).trans hh) (by norm_num))
    exact fun y hy => (hm y).trans (((active ht hv hl hy).2).trans (by linarith only [ha]))
  have h₁ := he _ (last_path L) (fun y => (components y).1)
  have h₂ := he _ (paths L).2.1 (fun y => (components y).2.1)
  have h₃ := he _ (paths L).2.2.1 (fun y => (components y).2.2)
  refine ⟨h₁,?_⟩
  have h₄ := ((h₁.times h₁).plus (h₂.times h₂)).plus (h₃.times h₃)
  refine (h₄.sq_up ?_).congr ?_
  · rw [constant]
    linarith only [show 0 ≤ 4^n * (levelSq σ x)^2 by positivity]
  intro y _
  simp only [PairLog.sumSq,height,sq_abs,dispersion,←sq]

def factorCost (n : ℕ) := 4^n * (256 * allowance (constant n) n)

theorem factorCost_pos (n : ℕ) : 0 < factorCost n :=
  mul_pos (by positivity) (mul_pos (by norm_num) (allowance_pos (by unfold constant; positivity) _))

theorem factor (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hv : Reach n x v) (hl : σ^2 ≤ 𝒮 v) :
    At d (Sq (factorCost n/levelSq σ x)) n (fun y => dispersion last y * (𝒮 y)⁻¹) x := by
  have hp := (div_pos (step_pos L) hd).trans_le hσ
  have hx : 0 < levelSq σ x := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := energy hd hs hσ ht hv hl
  have hi := At.inverse (by positivity : 0 < levelSq σ x/8)
    (by unfold constant; positivity : 0 ≤ constant n) h₂ (fun y hy => (active ht hv hl hy).1)
  exact (h₁.times hi).sq_up (le_of_eq (by unfold factorCost;field_simp;ring))

end Tray
end Moat
