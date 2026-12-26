module

public import Moat.OrderSpec
public import Moat.Scales
public import Moat.Repulsion

/-! # A polynomial improvement over the cubic lower bound for both interactions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


namespace Power
variable {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)} {n : ℝ}

def root (n : ℝ) := n ^ ((80000:ℝ)⁻¹)

omit [NeZero L] in
theorem root_pos (hn : 0 < n) : 0 < root n := rpow_pos_of_pos hn _

omit [NeZero L] in
theorem root_n (hn : 0 < n) : root n ^ 80000 = n := by
  unfold root
  simpa only [Nat.cast_ofNat] using
    rpow_inv_natCast_pow (n:=80000) hn.le (by decide)

omit [NeZero L] in
theorem root_pow (hn : 0 < n) : root n ^ 239800 = n ^ (1199/400 : ℝ) := by
  rw [root,←rpow_mul_natCast hn.le]
  norm_num

omit [NeZero L] in
theorem root_dense : Tendsto root (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := (continuous_rpow_const (q := (80000:ℝ)⁻¹) (by positivity)).continuousWithinAt
    (x := 0) (s := Set.Ioi 0)
  simpa only [ContinuousWithinAt,zero_rpow (by positivity : (80000:ℝ)⁻¹ ≠ 0)] using! he

theorem canonical (h : State .hard N ψ) (hn : 0 < density L N)
    (hs : Small (root (density L N))) (hL : 1 ≤ density L N * L) :
    density L N ^ (1199/400:ℝ) * volume L < kinetic ψ := by
  have he : (N:ℝ) = root (density L N)^80000 * volume L := by
    rw [root_n hn,density,div_mul_cancel₀ _ (volume_pos _).ne']
  have hl := mul_le_mul_of_nonneg_right (hs.mono (by decide : 79798 ≤ 80000))
    (Nat.cast_nonneg (α:=ℝ) L)
  rw [root_n hn] at hl
  rw [←root_pow hn]
  exact hard_excludes h hs he (hL.trans hl)

theorem box_lower (L N : ℕ) [NeZero L] (hn : 0 < density L N)
    (hn' : density L N ≤ 1) (hs : Small (root (density L N))) (hL : 1 ≤ density L N * L) :
    density L N ^ (1199/400:ℝ) < box .hard L N := by
  obtain ⟨ψ,h,hg⟩ := exists_ground .hard L N (fun _ => particles_le hn')
  rw [box_val,hg,lt_div_iff₀ (volume_pos _)]
  simpa only [form,Repulsion.strength,zero_mul,zero_div,add_zero] using canonical h hn hs hL

omit [NeZero L] in
theorem thermodynamic (hn : 0 < n) (hn' : n < 1) (hs : 10000000000000000 * root n < 1) :
    n ^ (1199/400:ℝ) ≤ reduced .hard n := by
  have ht := floor_ratio hn
  have hu := (continuous_rpow_const (q := (80000:ℝ)⁻¹) (by positivity)).continuousAt.tendsto.comp ht
  have hv : Tendsto (fun L => 10000000000000000 * root (density L ⌊n*volume L⌋₊)) atTop
      (𝓝 (10000000000000000 * root n)) := hu.const_mul _
  refine le_of_tendsto_of_tendsto (ht.rpow_const (Or.inl hn.ne'))
    (reduced_bulk .hard hn hn' id _ tendsto_id ht) ?_
  have hc : Tendsto (fun L : ℕ => (n/2) * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually_const_lt (show n/2 < n by linarith),
    ht.eventually_lt_const hn',hc.eventually (eventually_ge_atTop 1),hv.eventually_lt_const hs]
    with L hl hpos hneg hL hsmall
  have : NeZero L := ⟨hl.ne'⟩
  have h₀ := lt_trans (by positivity : 0 < n/2) hpos
  exact (box_lower L _ h₀ hneg.le ⟨root_pos h₀,hsmall.le⟩
    (hL.trans (mul_le_mul_of_nonneg_right hpos.le (Nat.cast_nonneg L)))).le

end Power

theorem uniform_power_lower {n γ : ℝ} (hγ : 0 < γ) (u : Repulsion)
    (hn : 0 < n) (hn' : n < 1/2) (hs : 10000000000000000 * Power.root n < 1) :
    γ * n ^ (1199/400 : ℝ) / (1+54*u.inverse) ≤ energy γ u n := by
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  rw [div_le_iff₀ (by positivity),mul_comm (energy _ _ _)]
  exact (mul_le_mul_of_nonneg_left (Power.thermodynamic hn (by linarith) hs) hγ.le).trans
    (hard_comparison hγ u hn hn').2

theorem power_lower : ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ (γ : ℝ), 0 < γ → ∀ u : Repulsion,
    γ * n ^ (1199/400 : ℝ) / (1+54*u.inverse) ≤ energy γ u n := by
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs := (Power.root_dense.const_mul 10000000000000000).eventually_lt_const
    (show (10000000000000000:ℝ)*0 < 1 by norm_num)
  filter_upwards [self_mem_nhdsWithin,hid.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),hs]
    with n hn hn' hsmall
  exact fun _ hγ u => uniform_power_lower hγ u hn hn' hsmall

theorem power_bounds : Spec.PowerBounds := by
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [power_lower,self_mem_nhdsWithin,hid.eventually_lt_const zero_lt_one,
    tendsto_ell.eventually (eventually_ge_atTop 3000)] with n hb hn hn' hl
  exact fun γ hγ u => ⟨hb γ hγ u,uniform_log_upper hγ u hn hn' hl⟩

theorem beyond_cubic {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) :
    Tendsto (fun n => energy γ u n / n^3) (𝓝[>] 0) atTop := by
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  have hc : 0 < 1+54*u.inverse := by positivity
  refine tendsto_atTop_mono' _ ?_
    (((tendsto_rpow_neg_nhdsGT_zero (show (1199/400:ℝ) - 3 < 0 by norm_num)).atTop_mul_const hγ).atTop_div_const hc)
  filter_upwards [power_lower,self_mem_nhdsWithin] with n hn hp
  have hx : 0 < n := hp
  rw [rpow_sub hx,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
  exact (show n^(1199/400:ℝ)/n^3 * γ/(1+54*u.inverse) =
      γ*n^(1199/400:ℝ)/(1+54*u.inverse)/n^3 by ring).trans_le
    (div_le_div_of_nonneg_right (hn γ hγ u) (by positivity))

end Moat
