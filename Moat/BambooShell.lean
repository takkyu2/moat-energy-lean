module

public import Moat.TwillJump
public import Moat.SkeinNormal
public import Moat.Counting

/-! # A reproducing convolution for the omitted thin shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bamboo
open Moat.Cloud Moat.Pane Moat.Chords Moat.Spectral Moat.Aperture
variable {L : ℕ} [NeZero L] {a b d r s : ℝ} {X E I : Type} [Fintype X]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z S : Finset (Site L)} {k x y : Site L}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000

def filterShell (Z : Finset 𝑲) (s : ℝ) :=
  soften Z (Cloud.base (shell L (6*s))) 2

theorem core (hZ : Frame s Z) (n : ℕ) (hk : height k + 2*n*s ≤ 6*s) :
    soften Z (Cloud.base (shell L (6*s))) n k = 1 := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at hk
    exact ite_eq_left (mem_shell.mpr hk : k ∈ shell L (6*s))
  | succ n ih =>
    rw [soften,Cloud.avg,div_eq_iff hZ.pos.ne',one_mul]
    conv => rhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
    refine sum_congr rfl fun z hz => ih ?_
    push_cast at hk
    have he : gap z 0 ≤ s := (mem_filter.mp (hZ.admissible.2.2.1 hz)).2
    linarith only [hk,he,gap_back k z,change_g (k-z) k]

theorem mask_zero (d : ℝ) :
    Twill.mask d (0 : 𝑲) = 1 := by
  simp only [Twill.mask,Twill.weight,Twill.handle,Twill.factor,Twill.key,
    phase_comm _ 0,Skein.zero_phase,sub_self,mul_zero,add_zero,mul_one,norm_one,one_pow,inv_one]

theorem brick_mask (hZ : Frame s Z) (hd : 0 < d) (hl : 128/(s*L) ≤ d) (x y : 𝑲) :
    ‖brick Z x y‖^4 ≤ 16*Twill.mask d (y-x) := by
  have he := Twill.shift hd hl hZ y x y
  rw [sub_self,mask_zero,mul_one,brick_norm,Localized.kernel_swap,←brick_norm] at he
  exact he

theorem packet_bound (hZ : Frame s Z) (hd : 0 < d) (hl : 128/(s*L) ≤ d)
    (hL : 1 ≤ s*L) (x : 𝑲) (v : 𝑲 → E) :
    ‖∑ y, packet (filterShell Z s) x y • v y‖^2 ≤
      768*s*∑ y, Twill.mask d (y-x)*‖v y‖^2 := by
  have hs := hZ.1
  let K := Moat.kernel (shell L (6*s)) x
  have hk : (∑ i, ‖K i‖^2) ≤ 48*s := by
    change Moat.weight (Moat.kernel _ _) ≤ _
    rw [Moat.kernel_weight,div_le_iff₀ (volume_pos L)]
    exact (shell_card (by positivity : 0 ≤ 6*s) (by linarith only [hL])).trans_eq (by ring)
  have hh : (∑ y, ‖brick Z x y^2 • v y‖^2) ≤ 16*∑ y, Twill.mask d (y-x)*‖v y‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [norm_smul,mul_pow,norm_pow,←pow_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (brick_mask hZ hd hl x y) (sq_nonneg _)
  simp only [filterShell,soften_packet,base_eq,mul_comm (brick Z _ _ ^ 2),mul_smul]
  refine (Skein.dot K (fun y => brick Z x y^2 • v y)).trans ?_
  exact (mul_le_mul hk hh (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)

end Bamboo
end Moat
