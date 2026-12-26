module

public import Moat.PressureCost
public import Moat.LogUpper

/-! # Strong-repulsion limit uniform in density and transfer of the lower order
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

namespace Crush
variable {L N : ℕ} {n u : ℝ}

def above (n : ℝ) (L : ℕ) := ⌊n * volume L⌋₊ + 1

theorem above_lt (n : ℝ) (L : ℕ) [NeZero L] : n < density L (above n L) := by
  rw [density,lt_div_iff₀ (volume_pos L),above,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem above_limit (hn : 0 < n) :
    Tendsto (fun L => density L (above n L)) atTop (𝓝 n) := by
  have h : Tendsto (fun L => 1/volume L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_volume
  simpa only [add_zero,above,density,Nat.cast_add,Nat.cast_one,←add_div] using (floor_ratio hn).add h

theorem twice_density (L N : ℕ) : density L (2*N) = 2 * density L N := by
  simp only [density,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

theorem above_small (hn : 0 < n) (hn' : n < 1/2) :
    ∀ᶠ L in atTop, 0 < L ∧ 2*above n L ≤ L^2 := by
  filter_upwards [eventually_gt_atTop 0,(above_limit hn).eventually_lt_const hn'] with L h h'
  have : NeZero L := ⟨h.ne'⟩
  exact ⟨h,particles_le (by rw [twice_density];linarith)⟩

theorem price_limit (hn : 0 < n) (hn' : n < 1/2)
    (L N : ℕ → ℕ) (hl : Tendsto L atTop atTop)
    (hN : Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ _ : NeZero (L j),
      |price (L j) (N j) - reduced .hard (2*n)/n| < ε := by
  have h₂ : Tendsto (fun j => density (L j) (2*N j)) atTop (𝓝 (2*n)) := by
    simp_rw [twice_density]
    exact hN.const_mul _
  have he := (reduced_bulk .hard (by positivity) (by linarith) L _ hl h₂).div hN hn.ne'
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp he ε hε] with j hj
  intro inst
  simpa only [Pi.div_apply,Real.dist_eq,price,box_val,density,div_div_div_cancel_right₀ (volume_ne _)] using hj

theorem compare_box [NeZero L] (hu : 0 < u) (hn : 0 < n) (hn' : n < 1)
    (hle : n ≤ density L N) (hN : 2*N ≤ L^2) :
    reduced .hard n ≤ (1+54/u) * box (.finite u hu) L N + 100*density L N/L := by
  obtain ⟨ψ,h,hg⟩ := exists_ground (.finite u hu) L N (by simp)
  rw [box_val,hg,← mul_div_assoc,density,← mul_div_assoc 100,div_right_comm _ (volume L),
    ← add_div,le_div_iff₀ (volume_pos L),mul_comm]
  exact compare_state h hn hn' hle hN

theorem compare_reduced (hu : 0 < u) (hn : 0 < n) (hn' : n < 1/2) :
    reduced .hard n ≤ (1+54/u) * reduced (.finite u hu) n := by
  have he := reduced_bulk (.finite u hu) hn (by linarith) id _ tendsto_id (above_limit hn)
  have hc := ((above_limit hn).const_mul 100).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (he.const_mul (1+54/u)).add hc
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [above_small hn hn'] with L h
  have : NeZero L := ⟨h.1.ne'⟩
  exact compare_box (L := L) hu hn (by linarith) (above_lt n L).le h.2

end Crush
theorem hard_comparison {n γ : ℝ} (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hn' : n < 1/2) :
    energy γ u n ≤ energy γ .hard n ∧
    energy γ .hard n ≤ (1+54*u.inverse) * energy γ u n := by
  refine ⟨mul_le_mul_of_nonneg_left (reduced_le_hard u hn (by linarith)) hγ.le,?_⟩
  cases u with
  | hard => simp [Repulsion.inverse,Repulsion.strength]
  | finite a ha =>
    unfold energy
    rw [mul_left_comm,Repulsion.inverse,Repulsion.strength,←div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (Crush.compare_reduced ha hn hn') hγ.le

theorem difference_upper {n γ : ℝ} (hγ : 0 < γ) (u : Repulsion)
    (hn : 0 < n) (hn' : n < 1/2) (hl : 3000 ≤ ell n) :
    0 ≤ energy γ .hard n - energy γ u n ∧
    energy γ .hard n - energy γ u n ≤ 13824000000000 * u.inverse * γ * diluteScale n := by
  have h := hard_comparison hγ u hn hn'
  refine ⟨sub_nonneg.mpr h.1,?_⟩
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  have ht := mul_le_mul_of_nonneg_left (uniform_log_upper hγ u hn (by linarith) hl) hi
  linarith only [h.2,ht]

theorem lower_order_iff_hard :
    Spec.LowerOrder ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in 𝓝[>] (0:ℝ),
      c*diluteScale n ≤ reduced .hard n := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := h .hard
    exact ⟨c,hc,he.mono fun _ ht => by simpa [energy] using ht 1 zero_lt_one⟩
  · rintro ⟨c,hc,he⟩ u
    have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
    have hd : 0 < 1 + 54*u.inverse := by positivity
    refine ⟨c/(1+54*u.inverse),by positivity,?_⟩
    have hm : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [he,self_mem_nhdsWithin,hm.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)]
      with n hn h₁ h₂
    intro γ hγ
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm (energy _ _ _)]
    exact le_trans (by rw [mul_comm c γ,mul_assoc];exact mul_le_mul_of_nonneg_left hn hγ.le)
      (hard_comparison hγ u h₁ h₂).2

end Moat
