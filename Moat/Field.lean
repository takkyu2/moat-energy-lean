module

public import Moat.PairBounds

/-! # The quadratic field on a normalized hard-core vector
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

def quad (A : Pair X) : Op X := (1/2 : ℂ) • put₂ A

variable {V : Pair X} {m v : X → ℂ} {ψ : Wave X} {H C S t a s R p : ℝ}

theorem quad_apply (V : Pair X) (ψ : Wave X) :
    quad V ψ = (1/2 : ℂ) • put₂ V ψ := rfl

theorem quad_op (V : Pair X) (ψ : Wave X) :
    ‖quad V ψ‖ ≤ mass₂ V * ‖ψ‖ := by
  rw [quad_apply,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (put₂_op _ _)

theorem quad_comm (v : X → ℂ) (V : Pair X) (ψ : Wave X) :
    quad V (put v ψ) = put v (quad V ψ) := by
  rw [quad_apply,quad_apply,map_smul,(poly_put₂ _).commute (poly_put _)]

theorem quad_le (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hr : 0 ≤ R) (hp : 0 ≤ p) (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R)
    (hpp : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p)
    (hs : ∀ i j, V i j = V j i) (hb : PairBounds m V H C S) :
    ‖quad V ψ‖ ≤ H + C + S * (2*R+p) := by
  rw [quad_apply,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have hn : 0 ≤ 2*R+p := by positivity
  linarith only [put₂_le hf hu hr hR hpp hs,hb.hs,hb.row,
    mul_le_mul_of_nonneg_right hb.sum hn,mul_nonneg (mass₂_nonneg V) hn]

theorem lower_twice_le (v : X → ℂ) (h : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p) :
    ‖lower (conj v) (lower (conj v) ψ)‖ ≤ size v ^ 2 * p := by
  have h1 (i : X) : ‖ann i (lower (conj v) ψ)‖ ≤ size (conj v) * p := by
    rw [lower_apply]
    simp only [map_sum,map_smul]
    exact norm_linear_sum _ (h i)
  have h2 := norm_linear_sum (conj v) h1
  rw [←lower_apply] at h2
  simpa [size,pow_two,mul_assoc] using h2

theorem ann_put (v : X → ℂ) (i : X) (ψ : Wave X) :
    ann i (put v ψ) = put v (ann i ψ) +
      v i • (empty i ψ - create i (ann i ψ)) := by
  have he (j : X) : ann i (create j ψ) = create j (ann i ψ) +
      if i = j then empty i ψ - create i (ann i ψ) else 0 := by
    by_cases h : i = j
    · subst j; simp [ann_create]
    · simp [h,ann_create_ne h]
  simp [put_apply,map_sum,he,smul_add,smul_ite,sum_add_distrib]

theorem pair_on_field (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hm : ∀ i, ‖m i‖ ≤ t) (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R)
    (hv : ∀ i, ‖v i‖ ≤ 2*t^2) (hs : size v ≤ s) (hw : ‖put v ψ‖ ≤ a)
    (i : X) : ‖ann i (put v ψ)‖ ≤ t*a + s*R + 4*t^2 := by
  have ht := (norm_nonneg _).trans (hm i)
  have hs' := (size_nonneg _).trans hs
  have h1 : ‖put v (ann i ψ)‖ ≤ t*a + s*R := by
    have he : put v (ann i ψ) = m i • put v ψ + put v (ann i ψ - m i • ψ) := by
      rw [map_sub,map_smul]; abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((put_op _ _).trans
      (mul_le_mul hs (hR _) (norm_nonneg _) hs')))
    rw [norm_smul]
    exact mul_le_mul (hm _) hw (norm_nonneg _) ht
  have h2 : ‖empty i ψ - create i (ann i ψ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖empty i ψ‖ ≤ ‖ψ‖ := keep_norm _ _
    linarith [create_norm i (ann i ψ),ann_norm hf i]
  rw [ann_put]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_smul]
  exact (mul_le_mul (hv i) h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem square_field (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hv : size v ≤ s) (ha : rms v ≤ a) (h0 : ∑ i, conj (v i) * m i = 0)
    (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4*a)
    (hpp : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p)
    (hp : 0 ≤ p) (hs : s ≤ 1/4) :
    ‖put v (put v ψ)‖ ≤ s^2 * p + 4*a^2 := by
  have ha₀ := (rms_nonneg _).trans ha
  have h1 := (centered_lower v h0 hR).trans (mul_le_mul_of_nonneg_right (hv.trans hs)
    (show 0 ≤ 4*a by positivity))
  have h2 := mul_le_mul (show 2*rms v ≤ 2*a by linarith)
    (show ‖lower (conj v) ψ‖ + rms v ≤ 2*a by linarith)
    (add_nonneg (norm_nonneg _) (rms_nonneg _)) (by positivity)
  have h3 := (lower_twice_le v hpp).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) hv 2) hp)
  linarith only [put_twice_le hf hu v,h2,h3]

theorem mixed_field {T : Pair X} {Y Q : ℝ}
    (hv : size v ≤ s) (hT : mass₂ T ≤ S)
    (hu : ‖quad T ψ‖ ≤ Y) (hq : ‖put v (put v ψ)‖ ≤ Q) :
    ‖(put v + quad T) ((put v + quad T) ψ)‖ ≤ Q + (2*s+S)*Y := by
  have hs := (size_nonneg _).trans hv
  have hS := (mass₂_nonneg _).trans hT
  have h1 := (put_op v (quad T ψ)).trans (mul_le_mul hv hu (norm_nonneg _) hs)
  have h2 := (quad_op T (quad T ψ)).trans (mul_le_mul hT hu (norm_nonneg _) hS)
  simp only [LinearMap.add_apply,map_add,quad_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hq h1))
    ((norm_add_le _ _).trans (add_le_add h1 h2))).trans_eq ?_)
  ring

theorem field_error {T : Pair X} {D : X → ℂ} {z : ℂ} {Y J Q : ℝ}
    (hu : ‖ψ‖ = 1) (ht : ‖z‖ ≤ t) (hj : size (D + (2*z) • v) ≤ J)
    (hy : ‖quad T ψ‖ ≤ Y) (hq : ‖(put v + quad T) ((put v + quad T) ψ)‖ ≤ Q)
    (i : X) :
    ‖create i (put D ψ + (2*z) • (put v + quad T) ψ +
      (put v + quad T) ((put v + quad T) ψ))‖ ≤ J + 2*t*Y + Q := by
  have he : put D ψ + (2*z) • (put v + quad T) ψ =
      put (D + (2*z) • v) ψ + (2*z) • quad T ψ := by
    change putMap ψ D + _ = putMap ψ _ + _
    rw [map_add,map_smul,LinearMap.add_apply,smul_add,add_assoc]
    rfl
  have hd := put_op (D + (2*z) • v) ψ
  rw [hu,mul_one] at hd
  rw [he]
  refine (create_norm _ _).trans ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hd.trans hj) ?_)) hq))
  rw [norm_smul,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul (by linarith) hy (norm_nonneg _) (by linarith [norm_nonneg z])

omit [Fintype X] in
theorem sub_fits {φ : Wave X} (hf : Fits .hard ψ) (hg : Fits .hard φ) : Fits .hard (ψ-φ) :=
  (Finsupp.supported ℂ ℂ {m : Occ X | Allowed .hard m}).sub_mem hf hg

theorem shrinking_pair (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hm : ∀ i, ‖m i‖ ≤ t) (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R)
    (hv : ∀ i, ‖v i‖ ≤ 2*t^2) (hs : size v ≤ s) (hw : ‖put v ψ‖ ≤ a)
    {U : ℝ} {j : X} (hj : ‖ann j ψ - (m j • ψ + put v ψ)‖ ≤ U)
    (i : X) : ‖ann i (ann j ψ)‖ ≤ t*(t+R) + (t*a + s*R + 4*t^2) + U := by
  have ht := (norm_nonneg _).trans (hm i)
  have hh : Fits .hard (ann j ψ - (m j • ψ + put v ψ)) := by
    rw [←sub_sub]
    exact sub_fits (sub_fits (ann_fits hf _) (hf.smul _)) (put_fits hf _)
  have hh' := (ann_norm hh i).trans hj
  rw [map_sub,map_add,map_smul] at hh'
  have he : ‖ann i ψ‖ ≤ t+R := by
    have hi := norm_sub_norm_le (ann i ψ) (m i • ψ)
    rw [norm_smul,hu,mul_one] at hi
    linarith [hR i,hm i]
  have h1 := pair_on_field hf hu hm hR hv hs hw i
  have h2 := (norm_sub_norm_le _ _).trans hh'
  refine le_trans (by linarith only [h2] :
      ‖ann i (ann j ψ)‖ ≤ ‖m j • ann i ψ + ann i (put v ψ)‖ + U)
    (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h1)) le_rfl)
  rw [norm_smul]
  exact mul_le_mul (hm _) he (norm_nonneg _) ht

end HC
end Moat
