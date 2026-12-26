module

public import Moat.NestedShift

/-! # Only a quadratic number of dyadic errors for a test of all the windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

open Moat.Chords

variable {t δ d σ : ℝ} {Z : Finset (Site L)}
    {N : ℕ} {ψ : Wave (Site L)} {u : Repulsion}
    {M : Family L (Knot δ d) (Knot δ d)}

def osc (ψ : Wave (Site L)) (M : Family L (Knot δ d) (Knot δ d))
    (σ : ℝ) (Z : Finset (Site L)) :=
  bundle ψ M (gridPair L σ δ d - smear Z (interpolation L σ δ d))

omit [Fintype I] [Fintype J] in
theorem total_smear (Z : Finset (Site L)) (σ δ d : ℝ) (i j : Knot δ d) :
    smear Z (interpolation L σ δ d) i j =
      lifted Z (Chords.extend (lip d) (gridPair L σ δ d i j)) := by
  rw [lifted_smooth]
  rfl

theorem osc_sym (ψ : Wave (Site L)) (M : Family L (Knot δ d) (Knot δ d))
    (σ : ℝ) (Z : Finset (Site L)) : Symmetric (osc ψ M σ Z) := by
  intro k q
  unfold osc bundle
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply,total_smear]
  rw [lifted_sym Z _ k q,atom_comm _ _ k q,gridPair,pair_sym σ _ _ _ k q]

theorem osc_full (h : State .hard N ψ) (M : Family L (Knot δ d) (Knot δ d)) (σ : ℝ)
    (Z : Finset (Site L)) :
    rect (osc ψ M σ Z) univ univ =
      rect (model ψ M (grid σ) (grid σ)) univ univ := by
  unfold osc
  rw [rect_bundle_sub,rect_bundle,rect_bundle]
  simp only [total_smear,lifted_kill h.fits,sum_const_zero,sub_zero]
  change _ = rect (bundle ψ M (tensor (grid σ) (grid σ))) univ univ
  rw [rect_bundle]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symmetric_rect ..

theorem sqrt_cost (ψ : Wave (Site L)) (ht : 0 < t) :
    √(4*t)*cost ψ t = 2*√(volume L * kinetic ψ) := by
  have hv := volume_pos L
  have hh := kinetic_nonneg ψ
  apply (sq_eq_sq₀ (by unfold cost;positivity) (by positivity)).mp
  rw [cost,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  ring

def uniformFee (ψ : Wave (Site L)) (N : ℕ) (j : ℕ) (d t : ℝ) :=
  (j+1:ℝ)^2 * 144000000*lip d*√(volume L * kinetic ψ) +
    20000000*lip d*t*√(N*volume L)

theorem osc_bound (hψ : State u N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L)
    (hz : Sized t Z) (j : ℕ) (hj : 4^j*t ≤ 12) :
    |level (osc ψ M σ Z) (4^j*t)| ≤ uniformFee ψ N j d t := by
  have hp := lip_pos hd
  have hv := volume_pos L
  have he := nested_price hψ hm hδ hδ' hd hd' hσ ht hL hz j hj
  induction j with
  | zero =>
    rw [pow_zero,one_mul] at he ⊢
    have hh := (he _ _ (subset_refl _) (subset_refl _)).trans
      (mul_le_mul_of_nonneg_left (pay_base hψ ht hL hn) (by positivity))
    refine hh.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [base]
    have hx : √t * √(N*(t*volume L)) = t*√(N*volume L) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,sq_sqrt ht.le,sq_sqrt (by positivity),sq_sqrt (by positivity)]
      ring
    push_cast
    exact le_of_eq (by linear_combination 20000000 * lip d * hx)
  | succ j ih =>
    have h₀ : 0 < 4^j*t := by positivity
    have h₁ : t ≤ 4^j*t := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc] at he hj ⊢
    have hh := he.step (osc_sym ψ M σ Z) (by positivity) h₀
      (hL.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg L)))
      (hn.trans (mul_le_mul_of_nonneg_right h₁ hv.le)) (by linarith) le_rfl (subset_refl _)
    have hh' := ih (by linarith) (nested_price hψ hm hδ hδ' hd hd' hσ ht hL hz j (by linarith))
    have ht' : |level (osc ψ M σ Z) (4*(4^j*t))| - |level (osc ψ M σ Z) (4^j*t)| ≤
        18*((↑(j+1:ℕ)+1)*4000000*lip d*√(4*(4^j*t)))*cost ψ (4^j*t) :=
      (abs_sub_abs_le_abs_sub ..).trans hh
    rw [mul_assoc 18,mul_assoc _ (√(4*(4^j*t))),sqrt_cost _ h₀] at ht'
    unfold uniformFee at hh' ⊢
    push_cast at ht' ⊢
    have hz' := mul_nonneg hp.le (sqrt_nonneg (volume L * kinetic ψ))
    linarith only [hh',ht',hz',mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hz']

end Spectral
end Moat
