module

public import Moat.NettleEnergy
public import Moat.RowanThree

/-! # Kinetic duality with a separate price on the local contact pairing
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Nettle
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
open Moat.Mirror Moat.Aegis
variable {I : Type} [Fintype I] [Nonempty I] {r A B E : ℝ}
    {F : Finset (Site L)} {D : Site L → Wave (Site L)}
local notation "𝒀" => Wave (Space I 𝑲)
variable {W : Site L → Wave (Space I (Site L))}
local notation "𝔅" => (∑ x, ‖D x‖^2)
local notation "𝔇" => (fun x => record I r (D x))
def response (F : Finset 𝑲) (W : 𝑲 → 𝒀) (x : 𝑲) :=
  ∑ k, plane k x • (((g (momentum k)*high F k:ℝ):ℂ) • W k)

def test (r : ℝ) (W : 𝑲 → 𝒀) (D : 𝑲 → 𝑿) :=
  ∑ x, (⟪W x,record I r (D x)⟫_ℂ).re

omit [Nonempty I] in
theorem contact (F : Finset 𝑲) (W : 𝑲 → 𝒀) (D : 𝑲 → 𝑿) (r : ℝ) :
    test r (response F W) D =
      ∑ k, (⟪W k,(g (momentum k):ℂ) • ((high F k:ℂ) •
        record I r (fourier D k))⟫_ℂ).re := by
  simp only [test,response,sum_inner,Complex.re_sum]
  rw [sum_comm (f:=fun x k => (⟪plane k x •
    (((g (momentum k)*high F k:ℝ):ℂ) • W k),record I r (D x)⟫_ℂ).re)]
  simp only [fourier,map_sum,map_smul,smul_sum,inner_sum,Complex.re_sum,inner_smul_left,
    inner_smul_right,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg Complex.re (by ring)

omit [NeZero L] [Fintype I] [Nonempty I] in
theorem mix (hb : 0 < b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ A) (he : 0 ≤ E) :
    √E*√x + √A*√y ≤ √(E+A/b)*√(x+b*y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),add_sq,
    mul_pow,mul_pow,sq_sqrt he,sq_sqrt ha,sq_sqrt hx,sq_sqrt hy]
  have hh := sq_nonneg (b*√E*√y-√A*√x)
  simp only [sub_sq,mul_pow,sq_sqrt he,sq_sqrt ha,sq_sqrt hx,sq_sqrt hy] at hh
  field_simp
  linarith only [hh]

theorem dual (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 < b)
    (he : PairLog.expense a W ≤ E) (hp : 0 ≤ A)
    (hc : |test r (response F W) D| ≤ √A*√𝔅) (φ : 𝑿) :
    |∑ k, (⟪W k,(g (momentum k):ℂ) • Rowan.selected I r F φ k⟫_ℂ).re| ≤
      √(E+A/b)*√(expense b φ D) := by
  let f := fun k => mode k φ + fourier D k
  let v := fun k => (high F k:ℂ) • record I r (f k)
  let Y := ∑ k, g (momentum k)^2*‖f k‖^2
  have h₀ := PairLog.dual_bound (show (0:ℝ) ≤ 0 from le_rfl) W v
  have h₁ : PairLog.expense 0 W ≤ PairLog.expense a W := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have h₂ : ∑ k, symbol 0 (g (momentum k))*‖v k‖^2 ≤ Y := by
    simp only [symbol,zero_mul,add_zero,div_one]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases hk : k ∈ F <;> simp [v,Aegis.high,hk,preserve I hr]
  have hh := h₀.trans (mul_le_mul (sqrt_le_sqrt (h₁.trans he)) (sqrt_le_sqrt h₂)
    (sqrt_nonneg _) (sqrt_nonneg _))
  have h₃ : 0 ≤ PairLog.expense 0 W := sum_nonneg fun _ _ => by positivity
  have h₄ : 0 ≤ Y := sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mix hb h₄ (sum_nonneg fun _ _ => sq_nonneg _) hp (h₃.trans (h₁.trans he)))
  refine le_trans ?_ (add_le_add hh hc)
  simp only [contact,Rowan.selected,v,f,map_add,smul_add,inner_add_right,Complex.add_re,
    sum_add_distrib]
  exact (fun (x y : ℝ) => show |x| ≤ |x+y|+|y| by simpa using abs_sub (x+y) y) _ _

end Nettle
end Moat
