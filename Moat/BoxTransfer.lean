module

public import Moat.PowerLower

/-! # Transferring finite-volume lower bounds to both thermodynamic energies
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


namespace BoxTransfer
variable {n p : ℝ} {m k : ℕ}

def root (m : ℕ) (n : ℝ) := n ^ (m:ℝ)⁻¹

theorem thermodynamic (hm : 0 < m) (hp : (m:ℝ)⁻¹*k = p)
    (hbox : ∀ {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)} {x : ℝ},
      State .hard N ψ → Power.Small x → (N:ℝ) = x^m * volume L → 1 ≤ x^m*L →
        x^k * volume L < kinetic ψ)
    (hn : 0 < n) (hn' : n < 1) (hs : 10000000000000000 * root m n < 1) :
    n ^ p ≤ reduced .hard n := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht := floor_ratio hn
  have hu := (continuous_rpow_const (q := (m:ℝ)⁻¹) (by positivity)).continuousAt.tendsto.comp ht
  have hv : Tendsto (fun L => 10000000000000000 * root m (density L ⌊n*volume L⌋₊)) atTop
      (𝓝 (10000000000000000 * root m n)) := hu.const_mul _
  refine le_of_tendsto_of_tendsto (ht.rpow_const (Or.inl hn.ne'))
    (reduced_bulk .hard hn hn' id _ tendsto_id ht) ?_
  have hc : Tendsto (fun L : ℕ => (n/2) * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually_const_lt (show n/2 < n by linarith),
    ht.eventually_lt_const hn',hc.eventually (eventually_ge_atTop 1),hv.eventually_lt_const hs]
    with L hl hpos hneg hL hsmall
  have : NeZero L := ⟨hl.ne'⟩
  let N := ⌊n*volume L⌋₊
  have h₀ : 0 < density L N := lt_trans (by positivity : 0 < n/2) hpos
  let x := root m (density L N)
  have hx : x^m = density L N := rpow_inv_natCast_pow h₀.le hm.ne'
  have hx' : x^k = density L N ^ p := by
    unfold x root
    rw [←rpow_mul_natCast h₀.le,hp]
  obtain ⟨ψ,h,hg⟩ := exists_ground .hard L N (fun _ => particles_le hneg.le)
  have he := hbox (x:=x) h ⟨rpow_pos_of_pos h₀ _,hsmall.le⟩
    (by rw [hx,density,div_mul_cancel₀ _ (volume_pos _).ne'])
    (by rw [hx];exact hL.trans (mul_le_mul_of_nonneg_right hpos.le (Nat.cast_nonneg L)))
  change density L N ^ p ≤ box .hard L N
  rw [box_val,hg,le_div_iff₀ (volume_pos _),←hx']
  simpa only [form,Repulsion.strength,zero_mul,zero_div,add_zero] using he.le

theorem lower (hm : 0 < m) (hp : (m:ℝ)⁻¹*k = p)
    (hbox : ∀ {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)} {x : ℝ},
      State .hard N ψ → Power.Small x → (N:ℝ) = x^m * volume L → 1 ≤ x^m*L →
        x^k * volume L < kinetic ψ)
    {γ : ℝ} (hγ : 0 < γ) (u : Repulsion)
    (hn : 0 < n) (hn' : n < 1/2) (hs : 10000000000000000 * root m n < 1) :
    γ * n ^ p / (1+54*u.inverse) ≤ energy γ u n := by
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  rw [div_le_iff₀ (by positivity),mul_comm (energy _ _ _)]
  exact (mul_le_mul_of_nonneg_left (thermodynamic hm hp hbox hn (by linarith) hs) hγ.le).trans
    (hard_comparison hγ u hn hn').2

theorem both (hm : 0 < m) (hp : (m:ℝ)⁻¹*k = p)
    (hbox : ∀ {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)} {x : ℝ},
      State .hard N ψ → Power.Small x → (N:ℝ) = x^m * volume L → 1 ≤ x^m*L →
        x^k * volume L < kinetic ψ) :
    Spec.PolynomialBounds p := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : Tendsto (root m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := (continuous_rpow_const (q := (m:ℝ)⁻¹) (by positivity)).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt,zero_rpow (by positivity : (m:ℝ)⁻¹ ≠ 0)] using! he
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs := (hr.const_mul 10000000000000000).eventually_lt_const
    (show (10000000000000000:ℝ)*0 < 1 by norm_num)
  filter_upwards [self_mem_nhdsWithin,hid.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    hs,tendsto_ell.eventually (eventually_ge_atTop 3000)] with n hn hn' hsmall hl
  change n < 1/2 at hn'
  exact fun γ hγ u => ⟨lower hm hp hbox hγ u hn hn' hsmall,
    uniform_log_upper hγ u hn (by linarith) hl⟩

end BoxTransfer
end Moat
