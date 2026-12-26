module

public import Moat.LoomRepair
public import Moat.ShellRows

/-! # Control of the absolute row norm for later four-particle insertions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
open Moat.Chords Moat.Tiles Moat.Offset Moat.Ribbon
variable {L : ℕ} [NeZero L] {j i k p q : Site L} {x w α B b Z s t r : ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {f : Site L → ℝ} {A : Duet.Kernel L}
set_option exponentiation.threshold 5000

omit [NeZero L] in
theorem unsigned (Q : Site L) (A : Duet.Kernel L) (p q : Site L) :
    |Weave.sweep Q A p q| ≤ Weave.sweep Q (fun i j => |A i j|) p q := by
  simp only [Weave.sweep]
  repeat' first | exact le_rfl | refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)

theorem trace (w b Z : ℝ) (f : Site L → ℝ) (p : Site L) :
    Moss.absolute (repair w b Z f) p ≤ Duet.marginal (repair w b Z fun j => |f j|) p := by
  have hv := volume_pos L
  have he : (fun i j => |deposit w b Z f i j|) = deposit w b Z (fun j => |f j|) := by
    funext i j
    rw [deposit,abs_div,abs_mul,abs_of_nonneg (fan_nonneg ..),abs_of_pos (by positivity : 0 < 2*𝑽),deposit]
  apply sum_le_sum
  intro i _
  exact (unsigned 𝑺 (deposit w b Z f) i p).trans_eq (by rw [he];rfl)

theorem absolute (w b Z : ℝ) (f : Site L → ℝ) :
    Duet.first (Moss.absolute (repair w b Z f)) ≤
      Duet.first (Duet.marginal (repair w b Z fun j => |f j|)) := by
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
      (trace w b Z f p) 2) (volume_pos L).le

theorem first_shift (f : Site L → ℝ) :
    Duet.first (fun p => f (p-𝑺)/𝑽) = (∑ j, f j^2)/𝑽 := by
  have hv := volume_pos L
  have he : ∑ p, f (p-𝑺)^2 = ∑ j, f j^2 := Equiv.sum_comp (Equiv.subRight 𝑺) (fun j => f j^2)
  simp only [Duet.first,div_pow,←sum_div,he]
  field_simp

theorem first_bound (w : ℝ) (f : Site L → ℝ) :
    w * Duet.first (fun p => f (p-𝑺)/𝑽) ≤ norm w f := by
  rw [first_shift,norm,←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (volume_pos L).le
  exact sum_le_sum fun j _ => (mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (radius_min w j) (sq_nonneg _))

theorem first_pair (g f : Site L → ℝ) :
    Duet.first (g+f) ≤ 2*(Duet.first g + Duet.first f) := by
  have hh (i : Site L) : (g i+f i)^2 ≤ 2*(g i^2+f i^2) := by nlinarith only [sq_nonneg (g i-f i)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => hh i)
    (volume_pos L).le).trans_eq ?_
  rw [←mul_sum,sum_add_distrib,Duet.first,Duet.first]
  ring

theorem norm_nonneg (hw : 0 < w) (f : Site L → ℝ) : 0 ≤ norm w f :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (radius_pos hw _).le)
    (volume_pos L).le

theorem Space.absolute (s₀ : Space L w b Z) (f : Site L → ℝ) :
    w * Duet.first (Moss.absolute (repair w b Z f)) ≤ 1500000*Z^6*norm w f := by
  let g (j) := |f j|
  have hn : norm w g = norm w f := by simp only [norm,g,sq_abs]
  have he : Duet.marginal (repair w b Z g) =
      (fun p => g (p-𝑺)/𝑽) + Loom.side w b Z g := funext (s₀.marginal g)
  have hh := s₀.side g
  have hz := one_le_pow₀ s₀.factor.one (n:=6)
  have h₁ := mul_le_of_le_one_left (TripleSquare.first_ge (Loom.side w b Z g)) s₀.short
  refine (mul_le_mul_of_nonneg_left (Loom.absolute w b Z f) s₀.width.le).trans ?_
  rw [←hn,he]
  refine (mul_le_mul_of_nonneg_left (first_pair _ _) s₀.width.le).trans ?_
  linarith only [first_bound w g,h₁,hh,
    mul_le_mul_of_nonneg_right hz (norm_nonneg s₀.width g),norm_nonneg s₀.width g]

end Loom
end Moat
