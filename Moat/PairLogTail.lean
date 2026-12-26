module

public import Moat.PairLogWeight

/-! # Suppression of the outer logarithm by one weighted leg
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

theorem decay_steps (hf : ∀ q, 0 ≤ f q) (ht : 0 < t) (hD : 0 ≤ D)
    (hc : ∀ a, t ≤ a → ∑ q ∈ disk h a, f q ≤ D*a)
    (hj : u ≤ 2^j*t) :
    ∑ q ∈ disk h u \ disk h t, f q / (h q)^2 ≤ 4*D/t := by
  have hs : t ≤ 2*t := by linarith
  induction j generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hj
    rw [sdiff_eq_empty_iff_subset.mpr (disk_mono h hj),sum_empty]
    positivity
  | succ j ih =>
    have hb (v : ℝ) (hv : v ≤ 2*t) :
        ∑ q ∈ disk h v \ disk h t, f q / (h q)^2 ≤ 2*D/t := by
      refine (shell_square hf ht hv (hc _ hs)).trans_eq ?_
      field_simp
    rcases le_total u (2*t) with he|he
    · exact (hb u he).trans (div_le_div_of_nonneg_right (by linarith) ht.le)
    rw [pow_succ'] at hj
    have h₂ := ih (by positivity : 0 < 2*t) (fun a ha => hc a (hs.trans ha))
      (by linarith only [hj]) (by linarith)
    rw [show 4*D/(2*t) = 2*D/t by field_simp;ring] at h₂
    have heq := sum_sdiff (f:=fun q => f q/(h q)^2) (disk_mono h hs)
    have heq' := sum_sdiff (f:=fun q => f q/(h q)^2) (disk_mono h he)
    have heq'' := sum_sdiff (f:=fun q => f q/(h q)^2) (disk_mono h (hs.trans he))
    rw [show 4*D/t = 2*D/t + 2*D/t by ring]
    linarith only [heq,heq',heq'',h₂,hb _ le_rfl]

theorem initial (hf : ∀ q, 0 ≤ f q) (hd : 0 < δ) (hD : 0 ≤ D) (hh : ∀ q, δ ≤ h q)
    (hc : ∀ a, δ ≤ a → ∑ q ∈ disk h a, f q ≤ D*a^2) (ht : δ ≤ t) :
    ∑ q ∈ disk h t, f q / (h q)^2 ≤ D+8*D*(1+log (t/δ)) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/δ) (by norm_num : (1:ℝ)<2)
  have ha := outside_steps hf hd hD hc ht ((div_lt_iff₀ hd).mp hj).le
  rw [←sum_sdiff (disk_mono h ht),add_comm D]
  refine add_le_add ha ?_
  have hi (q : X) : f q / (h q)^2 ≤ f q / δ^2 :=
    div_le_div_of_nonneg_left (hf q) (by positivity) (pow_le_pow_left₀ hd.le (hh q) _)
  refine (sum_le_sum (fun q _ => hi q)).trans ?_
  rw [←sum_div,div_le_iff₀ (by positivity)]
  exact hc _ le_rfl

end PairLog
end Moat
