module

public import Moat.SmallPowers
public import Moat.Cutoff

/-! # Pass to infinite volume with a logarithmically widening cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
namespace Tune
variable {x A : ℝ} {q M : ℕ}

theorem choose_width (hx : 0 < x) (hx' : x ≤ 1/65536) (hA : 1 ≤ A) :
    ∃ M : ℕ, 0 < M ∧ x⁻¹ ≤ M ∧ A^2 ≤ x^64*M ∧ x^64*M ≤ 2*A^2 := by
  let M := ⌈A^2/x^64⌉₊
  have hA₀ : 0 < A := by linarith
  have hp : 0 < A^2/x^64 := by positivity
  have hm : 0 < M := Nat.ceil_pos.mpr hp
  have hh : A^2 ≤ x^64*M := (div_le_iff₀' (by positivity : 0 < x^64)).mp (Nat.le_ceil _)
  have hl : x^64 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hl' : x^63 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have ha : 1 ≤ A^2 := one_le_pow₀ hA
  have hu : (M : ℝ) < A^2/x^64 + 1 := Nat.ceil_lt_add_one hp.le
  refine ⟨M,hm,?_,hh,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < x^64)
    rw [show x^64*x⁻¹=x^63 by field_simp]
    exact hl'.trans (ha.trans hh)
  · have := mul_lt_mul_of_pos_left hu (by positivity : 0 < x^64)
    rw [mul_add,mul_div_cancel₀ _ (by positivity : x^64 ≠ 0),mul_one] at this
    linarith

theorem kernel_scales (hx : 0 < x) (hx' : x ≤ 1/65536) (hA : 1 ≤ A) (hAx : A*x ≤ 1)
    (hm : 0 < M) (hlo : A^2 ≤ x^64*M) (hhi : x^64*M ≤ 2*A^2) :
    amplitude (x^64) M ≤ major x A ∧
    64*M*amplitude (x^64) M ≤ x^28 ∧
    3 * amplitude (x^64) M / M ≤ driftCost x A ∧
    192*amplitude (x^64) M ≤ 192*major x A := by
  have hA₀ : 0 < A := by linarith
  have hM : 0 < (M : ℝ) := by exact_mod_cast hm
  have hh : amplitude (x^64) M ≤ major x A := by
    unfold amplitude major
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hM.le]
    linarith only [mul_le_mul_of_nonneg_left hhi (show 0 ≤ x^192 by positivity),
      show 0 ≤ A^2*x^192 by positivity]
  refine ⟨hh,?_,?_,mul_le_mul_of_nonneg_left hh (by norm_num)⟩
  · refine (mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 64*M)).trans ?_
    unfold major
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ A*x) hAx 3
    linarith only [mul_le_mul_of_nonneg_left hhi (show 0 ≤ A*x^32 by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ x^29 by positivity),
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ x^28 by positivity),show 0 ≤ x^28 by positivity]
  · unfold driftCost
    rw [div_le_div_iff₀ hM hA₀]
    unfold major at hh
    linarith only [mul_le_mul_of_nonneg_left hlo (show 0 ≤ x^96 by positivity),
      mul_le_mul_of_nonneg_right hh hA₀.le]

theorem fourth_root (hq : 16 ≤ q) :
    1 ≤ √(√(q : ℝ)) ∧ √(√(q : ℝ)) * ((2:ℝ)^q)⁻¹ ≤ 1 ∧ ((2:ℝ)^q)⁻¹ ≤ 1/65536 := by
  have h1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hh (y : ℝ) (h : 1 ≤ y) : √y ≤ y := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_sqrt (by linarith : 0 ≤ y)]
    nlinarith
  refine ⟨one_le_sqrt.mpr (one_le_sqrt.mpr h1),?_,?_⟩
  · rw [←div_eq_mul_inv,div_le_one (by positivity)]
    exact (hh _ (one_le_sqrt.mpr h1)).trans ((hh _ h1).trans
      (by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le))
  · rw [←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 65536 ≤ (2:ℕ)^q from Nat.pow_le_pow_right (n := 2) (by decide) hq)

def scale (q : ℕ) := ((2:ℝ)^q)⁻¹ ^ 64

theorem height_upper (u : Repulsion) {n : ℝ} (hn : 0 < n) (hn' : n < 1)
    (hq : 16 ≤ q) (hx : 0 < x) (hw : x ≤ ((2:ℝ)^q)⁻¹) (hnt : n ≤ (x^64/2)^2) :
    reduced u n ≤ 400000000*(x^64)^5 / √q := by
  let A := √(√(q : ℝ))
  obtain ⟨hA,hAx',hx₀⟩ := fourth_root hq
  have hx' := hw.trans hx₀
  have hAx := (mul_le_mul_of_nonneg_left hw (sqrt_nonneg (√q))).trans hAx'
  have hh := one_div_le_one_div_of_le hx hw
  rw [one_div,one_div,inv_inv] at hh
  obtain ⟨M,hM,hm,hlo,hhi⟩ := choose_width hx hx' hA
  have hmq : 2^q ≤ M := by
    exact_mod_cast hh.trans hm
  obtain ⟨ha,hs,hb,hd⟩ := kernel_scales hx hx' hA hAx hM hlo hhi
  obtain ⟨hlo',hhi'⟩ := major_bounds hx hx' hA hAx
  obtain ⟨ht,hs',hc,hj,hta⟩ := smallness hx hx' hlo' hhi'
  have hA2 : A^2 = √q := sq_sqrt (sqrt_nonneg _)
  have hcap := cap_square hx hx' hA hAx
  change 1 ≤ A at hA
  change trimerCap _ _ _ _ _ _ (4/A^2) ^ 2 ≤ 400000000*(x^64)^5/A^2 at hcap
  rw [hA2] at hcap
  refine over_large_boxes hM fun K hK => ?_
  let L := 64*M*K
  have : NeZero L := ⟨by unfold L; positivity⟩
  have hL : 2^q ≤ L := hmq.trans ((Nat.le_mul_of_pos_left M (by decide : 0 < 64)).trans
    (Nat.le_mul_of_pos_right _ hK))
  obtain ⟨f,hf₀,he,hD,hP⟩ := cutoff (by omega : 0 < q) hL
  have hD' : size f ≤ x⁻¹^2 := hD.trans (pow_le_pow_left₀ (by positivity) hh 2)
  exact (trimer_upper u hn hn' rfl hM hK hf₀ he hD' hP ha hs hb hd (by positivity)
    ht hs' hc hj hta hnt).trans (add_le_add hcap le_rfl)

end Tune
end HC
end Moat
