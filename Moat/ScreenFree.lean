module

public import Moat.Screen

/-! # Keeping an independent color free after constructing the record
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


def spare (z : Site L → ℂ) := Color.paint (Color.flat Bool) false z

def Clean (T : Tag L) :=
  ∀ x (z : Site L → ℂ) φ, lower (spare z) (T x φ) = T x (lower (spare z) φ)

def Limited (T : Tag L) (c : ℝ) :=
  Clean T ∧ ∀ x (φ : Ink L), ‖T x φ‖ ≤ c * ‖φ‖

theorem separate (z : Site L → ℂ) (f : Site L → ℝ) (x : Site L) :
    overlap (spare z) (channel f x) = 0 :=
  Color.different _ (by decide : false ≠ true) _ _

theorem separate_scale (z : Site L → ℂ) (f : Site L → ℝ) (x : Site L) (b : ℝ) :
    overlap (spare z) (Guard.scale b (channel f x)) = 0 := by
  apply orth_rev
  rw [Guard.overlap_scale,orth_rev (separate z f x),mul_zero]

theorem core_clean (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (ha : 0 < a) : Clean (V Z r b f g Q ha) := by
  intro x z φ
  apply Guard.core_comm ha (separate z f x)
  rintro (y|y|i)
  · exact separate_scale z f y _
  · exact separate_scale z g y _
  exact separate_scale z (Q i) x _

theorem Clean.put_free (h : Clean T) (f : Site L → ℝ) : Clean (put f T) := by
  intro x z φ
  rw [put,LinearMap.comp_apply,lower_raise,separate,zero_smul,add_zero,h]
  rfl

theorem Clean.smooth_free (h : Clean T) (Z : Finset (Site L)) (r : ℝ) : Clean (smooth Z r T) := by
  intro x z φ
  simp only [smooth_apply,map_sum,map_smul,h _ z φ]

theorem clean_low (Z : Finset (Site L)) (r b : ℝ) (g : Site L → ℝ)
    (Q : I → Site L → ℝ) (ha : 0 < a) (hf : ∀ x, weight (channel f x) ≤ a) :
    Solo (put f (V Z r b f g Q ha)) := by
  refine ⟨?_,fun x _ _ => (core_clean Z r b f g Q ha).put_free f x⟩
  intro x φ
  simp only [Fintype.sum_unique,one_mul]
  exact Guard.readout_bound (hf x) _ ha φ

def divided (c : ℝ) (T : Tag L) : Tag L := fun x => (c:ℂ)⁻¹ • T x

theorem Limited.solo (h : Limited T c) (hc : 0 < c) : Solo (divided c T) := by
  constructor
  · intro x φ
    simp only [Fintype.sum_unique,one_mul,divided,LinearMap.smul_apply,norm_smul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact pow_le_pow_left₀ (by positivity) ((inv_mul_le_iff₀ hc).mpr (h.2 x φ)) 2
  intro x _ _ z φ
  simp only [divided,LinearMap.smul_apply,map_smul]
  exact congrArg ((c:ℂ)⁻¹ • ·) (h.1 x z φ)

theorem P_divided (hc : 0 < c) (ψ : Wave (Site L)) (T : Tag L) (f g : Site L → ℝ) :
    P ψ T f g = c * P ψ (divided c T) f g := by
  rw [P_eq,P_eq,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [divided,LinearMap.smul_apply,inner_smul_left,map_inv₀,Complex.conj_ofReal,
    ←Complex.ofReal_inv,Complex.re_ofReal_mul,mul_inv_cancel_left₀ hc.ne']

theorem smooth_limit (hz : Admissible r Z) (hs : Solo T) :
    Limited (smooth Z r T) 4000000 := by
  have he : Clean T := fun x => hs.2 x () ()
  refine ⟨he.smooth_free Z r,fun x φ => ?_⟩
  rw [smooth_apply]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hz.K_bound x) (norm_nonneg φ)))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_of_sq_le_sq (by simpa only [Fintype.sum_unique,one_mul] using hs.1 y φ) (norm_nonneg _)

theorem Limited.plus (hT : Limited T a) (hU : Limited U b) : Limited (T+U) (a+b) := by
  constructor
  · intro x z φ
    simp only [Pi.add_apply,LinearMap.add_apply,map_add,hT.1 x z φ,hU.1 x z φ]
  intro x φ
  rw [Pi.add_apply,LinearMap.add_apply,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hT.2 x φ) (hU.2 x φ))

theorem high_limit (hz : Admissible r Z)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : Across.UnitMask g) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hb : 0 < b) (ha : 0 < a) (hf : ∀ y, weight (channel f y) ≤ a)
    (Q : I → Site L → ℝ) :
    Limited (smooth Z r (put g (V Z r b f g Q ha))) (√(192*r*t*4000000/a + 4000000^3/b^2)) := by
  have hr := ht.trans_le htr
  refine ⟨((core_clean Z r b f g Q ha).put_free g).smooth_free Z r,fun x φ => ?_⟩
  rw [smooth_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact hz.created ht htr ht' hl hg he hb ha hf (high Z r b f g Q) x φ

end Screen
end Moat
