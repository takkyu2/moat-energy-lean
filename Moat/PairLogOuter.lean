module

public import Moat.PairLogLayers

/-! # Logarithmic and bounded costs outside a transverse disk
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {X : Type*} [Fintype X] {h f : X → ℝ} {j : ℕ}

theorem half_log : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem shell_square (hf : ∀ q, 0 ≤ f q) (ht : 0 < t) (hu : u ≤ 2*t)
    {K : ℝ} (hc : ∑ q ∈ disk h (2*t), f q ≤ K) :
    ∑ q ∈ disk h u \ disk h t, f q / (h q)^2 ≤ K/t^2 := by
  rw [←mul_one_div K]
  have ha := sum_le_sum_of_subset_of_nonneg
    ((sdiff_subset (s:=disk h u) (t:=disk h t)).trans (disk_mono h hu)) (fun q _ _ => hf q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha.trans hc) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (hf q) (by positivity)
    (pow_le_pow_left₀ ht.le (annulus h hq).1.le _)

theorem outside_steps (hf : ∀ q, 0 ≤ f q) (ht : 0 < t) (hD : 0 ≤ D)
    (hc : ∀ a, t ≤ a → ∑ q ∈ disk h a, f q ≤ D*a^2)
    (hu : t ≤ u) (hj : u ≤ 2^j*t) :
    ∑ q ∈ disk h u \ disk h t, f q / (h q)^2 ≤ 8*D*(1+log (u/t)) := by
  have hl := log_nonneg ((one_le_div ht).mpr hu)
  induction j generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hj
    rw [le_antisymm hj hu,sdiff_self,bot_eq_empty,sum_empty]
    rw [le_antisymm hj hu] at hl
    positivity
  | succ j ih =>
    have hs : t ≤ 2*t := by linarith
    have hb : ∀ v, v ≤ 2*t → ∑ q ∈ disk h v \ disk h t, f q / (h q)^2 ≤ 4*D := by
      intro v hv
      refine (shell_square hf ht hv (hc _ hs)).trans_eq ?_
      field_simp
      ring
    rcases le_total u (2*t) with he|he
    · exact (hb u he).trans (by linarith only [hD,mul_nonneg hD hl])
    rw [pow_succ'] at hj
    have hu' := ht.trans_le hu
    have h₂ := ih (by positivity : 0 < 2*t) (fun a ha => hc a (hs.trans ha)) he
      (by linarith only [hj]) (log_nonneg ((one_le_div (by positivity)).mpr he))
    have heq := sum_sdiff (f:=fun q => f q/(h q)^2) (disk_mono h hs)
    have heq' := sum_sdiff (f:=fun q => f q/(h q)^2) (disk_mono h he)
    have heq'' := sum_sdiff (f:=fun q => f q/(h q)^2) (disk_mono h hu)
    rw [log_div hu'.ne' (by positivity),log_mul (by norm_num) ht.ne'] at h₂
    rw [log_div hu'.ne' ht.ne']
    linarith only [heq,heq',heq'',h₂,hb _ le_rfl,mul_le_mul_of_nonneg_left half_log hD]

end PairLog
end Moat
