module

public import Moat.AzaleaCombine

/-! # Uniform bound for the terms containing a low mode
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Azalea
open Moat.Mirror Moat.Flux Moat.Skein
variable {L : ℕ} [NeZero L] {I J K X E : Type} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d B C D a r σ e b : ℝ} {n : ℕ}
    {A : Symbol L J} {F : Symbol L K}
local notation "𝑽" => volume L


variable [Nonempty I] {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => Aegis.main I r S
local notation "𝑯₀" => Aegis.main I r (∅ : Finset (Site L))
variable {T : Input L K (Wave (Space I (Site L)))}
    {G : Site L → Site L → Site L → Wave (Space I (Site L))}


open Moat.Chords

theorem null (L : ℕ) [NeZero L] (d : ℝ) (n : ℕ) : Regular d 0 n (0 : Symbol L Unit) := by
  induction n with
  | zero =>
    rw [Regular]
    intro k
    simp
  | succ n ih =>
    rw [Regular]
    refine ⟨ih,fun v _ => ?_⟩
    have he : delta d v (0 : Symbol L Unit) = 0 := by funext w i; simp [delta]
    rw [he]
    exact ih

def small (a r d D : ℝ) (T : Input L K 𝑿) :=
  (1+9*a)*(2*r^2*(D*raw T) + (2*r*1*(4^4*D*raw T) +
    (6*r^2/1)*(4^6*D*single d (Aegis.main I r ∅) T + 4^8*D*Skein.pair d (Aegis.main I r ∅) T)))

theorem low (hr : 1 < r) (ha : 0 ≤ a) (hσ : 0 < σ) (hd : 0 < d)
    (hs : ∀ k p q, G k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q)
    (hF : Regular d D 8 F)
    (hv : build F T = bulk (PairLog.coefficient σ G)) (ψ : Wave (Site L)) :
    |three r G ψ| ≤ √(small a r d D T)*√(Truncated.cost a ψ) := by
  have he := Skein.estimate hF.toQuota T
  rw [field,isometry,hv,bulk_price] at he
  let z : Site L → Site L → 𝑿 := 0
  have hz : build (0 : Symbol L Unit) (0 : Input L Unit 𝑿) = pad z := by
    funext x
    simp [build,pad,z]
  have hm := plain (Aegis.main_gram I hr ∅) hr.le hd one_pos le_rfl (null L d 6) hF hz hv
  have hg : Off ∅ G := fun _ _ _ _ => by simp
  have hx := Skein.kinetic (F:=z) ha hr hσ (fun _ _ _ => by simp) hg hs ψ
  rw [show direct r z ψ = 0 by simp [direct,z],zero_add] at hx
  refine hx.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (sqrt_nonneg _))
  let Y := combined 𝑯₀ z (PairLog.coefficient σ G)
  have hb : PairLog.expense a Y ≤ (1+9*a)*∑ k, ‖Y k‖^2 := by
    rw [PairLog.expense,mul_sum]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (sq_nonneg _)
    rw [height,sq_abs,mul_comm (9:ℝ)]
    exact mul_le_mul_of_nonneg_left (g_sq_le_nine _) ha
  refine hb.trans (mul_le_mul_of_nonneg_left (hm.trans ?_) (by positivity))
  simp only [singleSum,z,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,mul_zero,zero_add,remainder,zero_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

end Azalea
end Moat
