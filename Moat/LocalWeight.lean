module

public import Moat.LocalParseval

/-! # Weighted local Parseval estimate without a growth factor in the number of modes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Lens
open Moat.Localized Moat.Spectral Moat.Dual
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {Z B : Finset (Site L)} {A D : ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]


def span (U : Site L → J → I → ℝ) (A : ℝ) :=
  ∀ p, ∑ j, ∑ i, (U p j i)^2 ≤ A

def stable (T : Site L → I → E →ₗ[ℂ] F) :=
  ∀ x φ, ∑ i, ‖T x i φ‖^2 ≤ ‖φ‖^2

def covers (Z : Finset (Site L)) (v : Site L → E) (w d : Site L → ℝ) :=
  (∀ a, 0 ≤ w a) ∧ (∀ q, 0 ≤ d q) ∧
    ∀ a q, v q ≠ 0 → a+q ∈ Z → 1 ≤ w a * d q

variable {U : Site L → J → I → ℝ} {T : Site L → I → E →ₗ[ℂ] F}
    {v : Site L → E} {w d : Site L → ℝ}

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem covers.dead (h : covers Z v w d) {a : Site L} (ha : w a = 0) : strip Z a v = 0 := by
  funext q
  by_cases hq : a+q ∈ Z
  · have hv : v q = 0 := by
      by_contra he
      have hh := h.2.2 a q he hq
      rw [ha,zero_mul] at hh
      exact not_le.mpr zero_lt_one hh
    simp [strip,hv]
  simp [strip,hq]

omit [InnerProductSpace ℂ E] in
theorem covers.charge (h : covers Z v w d) :
    ∑ a, (w a)⁻¹ * ∑ q, ‖strip Z a v q‖^2 ≤
      Z.card * ∑ q, d q * ‖v q‖^2 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  have he : (Z.card:ℝ)*(d q*‖v q‖^2) =
      ∑ a, if a+q ∈ Z then d q*‖v q‖^2 else 0 := by
    rw [←reindex Z (fun _ => d q*‖v q‖^2) 0 q,sum_const,nsmul_eq_mul]
  rw [he]
  refine sum_le_sum fun a _ => ?_
  by_cases hq : a+q ∈ Z
  · rw [strip,ite_eq_left hq,ite_eq_left hq]
    by_cases hn : v q = 0
    · simp [hn]
    have hb : w a ≠ 0 := fun he => by
      have hh := h.2.2 a q hn hq
      rw [he,zero_mul] at hh
      exact not_le.mpr zero_lt_one hh
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ ((h.1 a).lt_of_ne
      (Ne.symm hb))).mpr (by rw [mul_comm];exact h.2.2 a q hn hq)) (sq_nonneg _)
  simp [strip,hq]

omit [NeZero L] [InnerProductSpace ℂ F] in
theorem weighted {W : H → ℝ} (hw : ∀ i, 0 ≤ W i) (f : H → F)
    (hf : ∀ i, W i = 0 → f i = 0) :
    ‖∑ i, f i‖^2 ≤ (∑ i, W i) * ∑ i, (W i)⁻¹ * ‖f i‖^2 := by
  let u (i : H) := √(W i)
  have he (i : H) : u i * ((u i)⁻¹ * ‖f i‖) = ‖f i‖ := by
    by_cases hh : W i = 0
    · simp [hf i hh]
    exact mul_inv_cancel_left₀ (sqrt_ne_zero'.mpr ((hw i).lt_of_ne (Ne.symm hh))) _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  have hh := sum_mul_sq_le_sq_mul_sq univ u (fun i => (u i)⁻¹ * ‖f i‖)
  simp_rw [he] at hh
  simpa only [u,mul_pow,inv_pow,sq_sqrt (hw _)] using hh

omit [NeZero L] in
theorem span.bound (h : span U A) (p : Site L) (y : I → F) :
    ∑ j, ‖∑ i, (U p j i:ℂ) • y i‖^2 ≤ A * ∑ i, ‖y i‖^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h p) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i => |U p j i|) (fun i => ‖y i‖)

theorem group_bound (hz : 0 < (Z.card:ℝ)) (hw : covers Z v w d) (hU : span U A)
    (T : Site L → I → E →ₗ[ℂ] F) (k : Site L) :
    (Z.card:ℝ)^2 * ∑ j, ‖fourier (fun x => mix (blur Z U) T x j (synthesize v x)) k‖^2 ≤
      (∑ a, w a)*∑ a, (w a)⁻¹ * (A*∑ i, ‖fourier
        (fun x => T x i (synthesize (strip Z a v) x)) k‖^2) := by
  let y (a : Site L) (i : I) := fourier (fun x => T x i (synthesize (strip Z a v) x)) k
  let V (j : J) (a : Site L) := ∑ i, (U (k+a) j i:ℂ) • y a i
  have hd (j : J) (a : Site L) (ha : w a = 0) : V j a = 0 := by
    simp [V,y,hw.dead ha,synthesize,fourier]
  have he := sum_le_sum (s:=univ) fun j _ => weighted hw.1 (V j) (hd j)
  have hh (j : J) : (∑ a, V j a) =
      (Z.card:ℂ) • fourier (fun x => mix (blur Z U) T x j (synthesize v x)) k :=
    (pieces hz U T v k j).symm
  simp_rw [hh,norm_smul,Complex.norm_natCast,mul_pow,←mul_sum] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => hw.1 _))
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (hU.bound (k+a) (y a)) (inv_nonneg.mpr (hw.1 a))

theorem stable.cost (hT : stable T) (v : Site L → E) :
    ∑ k, ∑ i, ‖fourier (fun x => T x i (synthesize v x)) k‖^2 ≤
      ∑ q, ‖v q‖^2 := by
  rw [sum_comm]
  simp_rw [parseval]
  rw [sum_comm]
  refine (sum_le_sum fun x _ => hT x (synthesize v x)).trans_eq ?_
  rw [←parseval]
  simp_rw [inversion]

/-- Finite version of the local Parseval estimate (172). The field is specified
by its actual Fourier coefficients. Only the frequencies meeting a translate of
the averaging set contribute. No norm continuity is required of the test. -/
theorem local_parseval (hz : 0 < (Z.card:ℝ)) (hw : covers Z v w d) (hU : span U A)
    (hT : stable T) (ha : 0 ≤ A) (hc : ∑ a, w a ≤ D * Z.card) :
    ∑ x, ∑ j, ‖mix (blur Z U) T x j (synthesize v x)‖^2 ≤
      D*A*∑ q, d q * ‖v q‖^2 := by
  have he := sum_le_sum (s:=univ) fun k _ => group_bound hz hw hU T k
  rw [←mul_sum,sum_comm (f:=fun k j =>
    ‖fourier (fun x => mix (blur Z U) T x j (synthesize v x)) k‖^2),←mul_sum] at he
  simp_rw [parseval] at he
  rw [sum_comm (f:=fun j x => ‖mix (blur Z U) T x j (synthesize v x)‖^2)] at he
  rw [←mul_le_mul_iff_right₀ (pow_pos hz 2)]
  refine he.trans ?_
  rw [sum_comm (f:=fun k a => (w a)⁻¹ * (A*∑ i, ‖fourier
    (fun x => T x i (synthesize (strip Z a v) x)) k‖^2))]
  have hf := sum_nonneg (s:=univ) (fun a _ => hw.1 a)
  refine le_trans (b:=(∑ a, w a)*(A*∑ a, (w a)⁻¹*∑ q, ‖strip Z a v q‖^2)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ hf
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [←mul_sum,←mul_sum,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hT.cost _) ha) (inv_nonneg.mpr (hw.1 a))
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left hw.charge ha)
    (mul_nonneg ha (sum_nonneg fun a _ => mul_nonneg (inv_nonneg.mpr (hw.1 a))
      (sum_nonneg fun _ _ => sq_nonneg _))) (hf.trans hc)).trans_eq ?_
  ring

end Lens
end Moat
