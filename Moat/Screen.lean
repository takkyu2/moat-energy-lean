module

public import Moat.CloudSquare
public import Moat.RecordSignal

/-! # Three lists of supplementary modes at each lattice site
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Screen
open Moat.Spectral Moat.Record Moat.Cloud Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] {Z : Finset (Site L)}
    {a b t r d c : ℝ} {f g m : Site L → ℝ} {Q : I → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L}


def remote (Q : I → Site L → ℝ) (x : Site L) := fun i => channel (Q i) x

def bank (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (x : Site L) :=
  Guard.join (Guard.list b (K Z (thick L r) x) (channel f))
    (Guard.join (Guard.list b (M Z x) (channel g))
      (fun i => Guard.scale b (remote Q x i)))

def V (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (ha : 0 < a) : Tag L :=
  fun y => Guard.core (channel f y) (bank Z r b f g Q y) ha

def put (m : Site L → ℝ) (T : Tag L) : Tag L :=
  fun y => raise (channel m y) ∘ₗ T y

def smooth (Z : Finset (Site L)) (r : ℝ) (T : Tag L) : Tag L :=
  fun x => ∑ y, (K Z (thick L r) x y:ℂ) • T y

theorem smooth_apply (Z : Finset (Site L)) (r : ℝ) (T : Tag L) (x : Site L) (φ : Ink L) :
    smooth Z r T x φ = ∑ y, (K Z (thick L r) x y:ℂ) • T y φ := by
  rw [smooth,LinearMap.sum_apply]
  rfl

theorem low (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (x : Site L) :
    Guard.Included (Guard.list b (K Z (thick L r) x) (channel f))
      (bank Z r b f g Q x) := Guard.left _ _

theorem high (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (x : Site L) :
    Guard.Included (Guard.list b (M Z x) (channel g)) (bank Z r b f g Q x) :=
  (Guard.left _ _).trans (Guard.right _ _)

theorem last (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (x : Site L) :
    Guard.Included (fun i => Guard.scale b (remote Q x i)) (bank Z r b f g Q x) :=
  (Guard.right _ _).trans (Guard.right _ _)

theorem shifted (h : ∀ k, f k*g k = 0) (x y : Site L) :
    overlap (channel f x) (channel g y) = 0 := by
  let G (i : Bool) := if i then f else g
  have he := overlap_frequencies G x y true false
  simp only [frequencies,copy,Color.flat_same,packets,G,ite_true,Bool.false_eq_true,ite_false,
    ←Complex.ofReal_mul,h,Complex.ofReal_zero,mul_zero,sum_const_zero] at he
  rw [channel,channel,Color.flat_same]
  exact he

theorem low_trace (hz : Admissible r Z) (hb : b^2*4000000 ≤ 1) (ha : 0 < a)
    (hf : ∀ x, weight (channel f x) ≤ a) (x : Site L) :
    Guard.trace (Guard.list b (K Z (thick L r) x) (channel f)) ≤ a := by
  rw [Guard.list_trace]
  refine le_trans ?_ (mul_le_of_le_one_left ha.le hb)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hz.K_bound x) ha.le)) (sq_nonneg _)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

theorem penalty (hz : Admissible r Z) (hb : b^2*4000000 ≤ 1) (ha : 0 < a)
    (hf : ∀ x, weight (channel f x) ≤ a)
    (hg : ∀ k, g k * f k = 0) (hQ : ∀ i k, Q i k * f k = 0) (x : Site L) :
    Guard.penalty (channel f x) (bank Z r b f g Q x) a ≤ a := by
  rw [bank,Guard.penalty_join,Guard.penalty_join]
  have he (z : Site L) : overlap (Guard.list b (M Z x) (channel g) z) (channel f x) = 0 := by
    rw [Guard.list,Guard.overlap_scale,shifted hg,mul_zero]
  have hq (i : I) : overlap (Guard.scale b (remote Q x i)) (channel f x) = 0 := by
    rw [Guard.overlap_scale,remote,channel_overlap (hQ i),mul_zero]
  rw [Guard.penalty_none he,Guard.penalty_none hq,add_zero,add_zero]
  exact (Guard.penalty_le ha (hf x) _).trans (low_trace hz hb ha hf x)

end Screen
end Moat
