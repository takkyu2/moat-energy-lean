module

public import Moat.LogPowerSpec
public import Moat.BoxTransfer

/-! # Passing a lower bound with a power of the logarithm to infinite volume
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


namespace BoxTransfer

variable {n C p X : ℝ} {k : ℕ}

theorem root_eight (hn : 0 < n) :
    (root 8 n)^8 = n ∧ (root 8 n)^20 = n^(5/2:ℝ) := by
  refine ⟨rpow_inv_natCast_pow hn.le (by decide),?_⟩
  rw [root,←rpow_mul_natCast hn.le]
  norm_num

theorem log_thermodynamic (hc : 0 < C)
    (hbox : ∀ {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)} {x : ℝ},
      State .hard N ψ → 0 < x → x ≤ X → (N:ℝ) = x^8*volume L → 1 ≤ (x^8)^k*L →
        x^20*volume L/(C*ell (x^8)^p) < kinetic ψ)
    (hn : 0 < n) (hn' : n < 1) (hs : root 8 n < X) :
    n ^ (5/2:ℝ) / (C*ell n^p) ≤ reduced .hard n := by
  have ht := floor_ratio hn
  have hv : Tendsto (fun L => root 8 (density L ⌊n*volume L⌋₊)) atTop (𝓝 (root 8 n)) :=
    ht.rpow_const (Or.inl hn.ne')
  have hl : 0 < ell n := log_pos ((one_lt_div hn).mpr hn')
  have he : Tendsto (fun L => ell (density L ⌊n*volume L⌋₊)) atTop (𝓝 (ell n)) :=
    (tendsto_const_nhds.div ht hn.ne').log (by positivity : (1:ℝ)/n ≠ 0)
  refine le_of_tendsto_of_tendsto ((ht.rpow_const (p:=5/2) (Or.inl hn.ne')).div
    ((he.rpow_const (p:=p) (Or.inl hl.ne')).const_mul C) (by positivity))
    (reduced_bulk .hard hn hn' id _ tendsto_id ht) ?_
  have hL : Tendsto (fun L : ℕ => (n/2)^k * (L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually_const_lt (show n/2 < n by linarith),
    ht.eventually_lt_const hn',hL.eventually (eventually_ge_atTop 1),hv.eventually_lt_const hs]
    with L hpos hden hneg hlarge hsmall
  have : NeZero L := ⟨hpos.ne'⟩
  let N := ⌊n*volume L⌋₊
  have h₀ : 0 < density L N := lt_trans (by positivity : 0 < n/2) hden
  let x := root 8 (density L N)
  obtain ⟨hx,hx'⟩ := root_eight h₀
  obtain ⟨ψ,h,hg⟩ := exists_ground .hard L N (fun _ => particles_le hneg.le)
  have hb := hbox (x:=x) h (rpow_pos_of_pos h₀ _) hsmall.le
    (by rw [hx,density,div_mul_cancel₀ _ (volume_pos _).ne'])
    (by rw [hx];exact hlarge.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hden.le _) (Nat.cast_nonneg L)))
  change density L N ^ (5/2:ℝ) / (C*ell (density L N)^p) ≤ box .hard L N
  rw [box_val,hg,le_div_iff₀ (volume_pos _),div_mul_eq_mul_div]
  dsimp only [x] at hb
  rw [hx',hx] at hb
  simpa only [form,Repulsion.strength,zero_mul,zero_div,add_zero] using hb.le

theorem log_both (hc : 0 < C) (hx : 0 < X)
    (hbox : ∀ {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)} {x : ℝ},
      State .hard N ψ → 0 < x → x ≤ X → (N:ℝ) = x^8*volume L → 1 ≤ (x^8)^k*L →
        x^20*volume L/(C*ell (x^8)^p) < kinetic ψ) :
    Spec.LogPower C p := by
  have hr : Tendsto (root 8) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := (continuous_rpow_const (q := ((8:ℕ):ℝ)⁻¹) (by positivity)).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt,zero_rpow (by positivity : ((8:ℕ):ℝ)⁻¹ ≠ 0)] using! he
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin,hid.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    hr.eventually_lt_const hx,tendsto_ell.eventually (eventually_ge_atTop 3000)]
    with n hn hn' hsmall hl
  change n < 1/2 at hn'
  intro γ hγ u
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  refine ⟨?_,uniform_log_upper hγ u hn (by linarith) hl⟩
  rw [div_le_iff₀ (by positivity),mul_comm (energy _ _ _)]
  exact (mul_le_mul_of_nonneg_left
    (log_thermodynamic hc hbox hn (by linarith) hsmall) hγ.le).trans
    (hard_comparison hγ u hn hn').2

end BoxTransfer
end Moat
