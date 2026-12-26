module

public import Moat.TrayRun

/-! # The probability kernel of repeated square averaging on the torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

variable {w : ℝ} {m : ℕ} {Z : Finset (Site L)} {v k : Site L}
    {W : Site L → I → ℝ} {ρ : Index L → Site L}

def distribution (Z : Finset (Site L)) : ℕ → Site L → ℝ
  | 0 => fun v => if 0 = v then 1 else 0
  | n+1 => fun v => (∑ z ∈ Z, distribution Z n (v-z))/Z.card

theorem nonnegative (Z : Finset (Site L)) (n : ℕ) (v : Site L) : 0 ≤ distribution Z n v := by
  induction n generalizing v with
  | zero => simp only [distribution];split <;> norm_num
  | succ n ih =>
    rw [distribution]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (Nat.cast_nonneg _)

theorem probability (hz : 0 < (Z.card:ℝ)) (n : ℕ) : ∑ v, distribution Z n v = 1 := by
  induction n with
  | zero => simp [distribution]
  | succ n ih =>
    simp only [distribution,←sum_div]
    rw [sum_comm]
    have he (z : Site L) : ∑ v, distribution Z n (v-z) = 1 :=
      (Equiv.sum_comp (Equiv.subRight z) (distribution Z n)).trans ih
    rw [sum_congr rfl (fun z _ => he z),sum_const,nsmul_eq_mul,mul_one,div_self hz.ne']

theorem width (ht : ∀ z ∈ Z, gap z 0 ≤ t) (h : distribution Z n k ≠ 0) :
    gap k 0 ≤ 2*n*t := by
  induction n generalizing k with
  | zero =>
    have he : 0 = k := by by_contra hn; simp [distribution,hn] at h
    simp [←he,gap_zero]
  | succ n ih =>
    simp only [distribution] at h
    have hh : (∑ z ∈ Z, distribution Z n (k-z)) ≠ 0 := fun he => h (by rw [he,zero_div])
    obtain ⟨z,hz,he⟩ := exists_ne_zero_of_sum_ne_zero hh
    push_cast
    linarith only [Cloud.gap_back k z,gap_tri 0 (k-z) k,gap_comm 0 (k-z),gap_comm 0 k,
      ih he,ht z hz]

theorem expand (W : Site L → I → ℝ) (Z : Finset (Site L)) (n : ℕ) (k : Site L) (i : I) :
    run Z W n k i = ∑ v, distribution Z n v*W (k+v) i := by
  induction n generalizing k with
  | zero => simp [run,distribution]
  | succ n ih =>
    rw [run,Trio.smooth,Lens.blur]
    simp only [Trio.row,distribution,ih,div_mul_eq_mul_div,sum_mul,←sum_div]
    conv => rhs;arg 1;rw [sum_comm]
    refine congrArg (·/(Z.card:ℝ)) (sum_congr rfl fun z _ => ?_)
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun v => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right]
    rw [show k+z+v = k+(v+z) by abel]

theorem integrate (f : Site L → ℝ) (Z : Finset (Site L)) (n : ℕ) (k : Site L) :
    level Z f n k = ∑ v, distribution Z n v*f (k+v) :=
  expand (fun v (_ : Unit) => f v) Z n k ()

end Tray
end Moat
