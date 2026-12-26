module

public import Moat.BathMoments

/-! # The variational principle for an arbitrary displacement of orthogonal modes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


variable {A p q : ℝ} {f : Site L → Y → ℂ} (m : Site L → ℂ) (χ : Wave Y)

theorem scaled (h : Estimate L A μ p q)
    (hf : Lift.Ortho f) {c s : ℝ} (hs : 0 < s) (hcs : c^2+s^2=1) :
    A*‖χ‖^2 + μ * total (shift (base f c) m) χ ≤
      motion (shift (base f c) m) χ + q*curvature (shift (base f c) m) χ +
      p*double (shift (base f c) m) χ +
      100 * total (shift (base f c) m) χ / L := by
  let t (i : Site L) := m i / (s:ℂ)
  have hm (i : Site L) : (s:ℂ)*t i = m i := mul_div_cancel₀ _ (by exact_mod_cast hs.ne')
  have ht := total_limit f c χ hm
  have ha := (layer_one t χ).const_mul A
  have hb := ((motion_limit f c χ hm).add ((curvature_limit f c χ hm).const_mul q)).add
    ((double_limit f c χ hm).const_mul p)
  have he := le_of_tendsto_of_tendsto (ha.add (ht.const_mul μ))
    (hb.add ((ht.const_mul 100).div_const (L:ℝ))) (Eventually.of_forall fun k =>
      h.linear (tensor χ (pulse t (k+2))) (blend_ortho hf hcs))
  apply (mul_le_mul_iff_left₀ (factor_pos t)).mp
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem continuous_total (f : Site L → Y → ℂ) :
    Continuous fun c => total (shift (base f c) m) χ := by
  simp only [total,shift_apply,base,LinearMap.smul_apply]
  fun_prop

theorem continuous_double (f : Site L → Y → ℂ) :
    Continuous fun c => double (shift (base f c) m) χ := by
  simp only [double,shift_apply,base,LinearMap.smul_apply,map_add,map_smul]
  fun_prop

theorem continuous_motion (f : Site L → Y → ℂ) :
    Continuous fun c => motion (shift (base f c) m) χ := by
  simp only [motion,stencil,shift_apply,base,LinearMap.smul_apply]
  fun_prop

theorem continuous_curvature (f : Site L → Y → ℂ) :
    Continuous fun c => curvature (shift (base f c) m) χ := by
  simp only [curvature,stencil,shift_apply,base,LinearMap.smul_apply]
  fun_prop

theorem displaced (h : Estimate L A μ p q)
    (hf : Lift.Ortho f) :
    A*‖χ‖^2 + μ * total (shift (fun i => lower (f i)) m) χ ≤
      motion (shift (fun i => lower (f i)) m) χ +
        q*curvature (shift (fun i => lower (f i)) m) χ +
        p*double (shift (fun i => lower (f i)) m) χ +
        100 * total (shift (fun i => lower (f i)) m) χ / L := by
  rw [show (fun i => lower (f i)) = base f 1 by ext i; simp [base]]
  have ht := (continuous_total m χ f).continuousWithinAt (x:=1) (s:=Set.Iio 1) |>.tendsto
  have hd := (continuous_double m χ f).continuousWithinAt (x:=1) (s:=Set.Iio 1) |>.tendsto
  have hk := (continuous_motion m χ f).continuousWithinAt (x:=1) (s:=Set.Iio 1) |>.tendsto
  have hq := (continuous_curvature m χ f).continuousWithinAt (x:=1) (s:=Set.Iio 1) |>.tendsto
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add (ht.const_mul μ))
    (((hk.add (hq.const_mul q)).add (hd.const_mul p)).add ((ht.const_mul 100).div_const (L:ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with c hc hl
  have ha : 0 < 1-c^2 := by
    change c < 1 at hc
    change 0 < c at hl
    nlinarith
  exact scaled m χ h hf (sqrt_pos.mpr ha) (by rw [sq_sqrt ha.le];ring)

end Bath
end Moat
