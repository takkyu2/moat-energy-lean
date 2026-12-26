module

public import Moat.LoomFan
public import Moat.FeatherLimit

/-! # A symmetric correction with exact primary marginal and two bounded residual rows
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

def deposit (w b Z : ℝ) (f : Site L → ℝ) (p q : Site L) :=
  f (p-𝑺) * fan w b Z (p-𝑺) q / (2*𝑽)
def repair (w b Z : ℝ) (f : Site L → ℝ) := Weave.sweep 𝑺 (deposit w b Z f)
def side (w b Z : ℝ) (f : Site L → ℝ) (p : Site L) :=
  (transfer (fan w b Z) f p + transfer (back w b Z) f p)/𝑽
def norm (w : ℝ) (f : Site L → ℝ) := (∑ j, f j^2*radius w j)/𝑽

theorem norm_eq (hw : 0 < w) (f : Site L → ℝ) :
    norm w f = w^3*Feather.expense w f := by
  simp only [norm,radius_scaled hw,Feather.expense,Feather.loadRow]
  have hv := volume_pos L
  field_simp
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem repair_full (w b Z : ℝ) (f : Site L → ℝ) : Duet.Full 𝑺 (repair w b Z f) :=
  Weave.symmetric ..

theorem deposit_col (w b Z : ℝ) (f : Site L → ℝ) (p : Site L) :
    Weave.col (deposit w b Z f) p = transfer (fan w b Z) f p/(2*𝑽) := by
  unfold Weave.col transfer deposit
  rw [←sum_div]
  exact congrArg (· / (2*𝑽)) (Fintype.sum_equiv (Equiv.subRight 𝑺) _ _ (fun _ => rfl))

theorem deposit_tail (w b Z : ℝ) (f : Site L → ℝ) (p : Site L) :
    Weave.tail 𝑺 (deposit w b Z f) p = transfer (back w b Z) f p/(2*𝑽) := by
  unfold Weave.tail transfer deposit
  rw [←sum_div]
  refine congrArg (· / (2*𝑽)) (Fintype.sum_equiv (Equiv.subRight 𝑺) _ _ fun i => ?_)
  rw [Equiv.subRight_apply,back,other,Weave.last,show 𝑺-i-p = -(p+(i-𝑺)) by abel]

variable (s₀ : Space L w b Z)
include s₀

theorem Space.occupied (f : Site L → ℝ) (p : Site L) :
    Weave.row (deposit w b Z f) p = f (p-𝑺)/(2*𝑽) := by
  rw [Weave.row]
  simp only [deposit,←sum_div,←mul_sum,s₀.total,mul_one]

theorem Space.marginal (f : Site L → ℝ) (p : Site L) :
    Duet.marginal (repair w b Z f) p = f (p-𝑺)/𝑽 + side w b Z f p := by
  rw [repair,Weave.marginal_sweep,s₀.occupied,deposit_col,deposit_tail,side]
  ring

theorem Space.bound {P : Site L → Site L → ℝ} (hp : Law (length w) (Z^6/𝑽) P)
    (f : Site L → ℝ) :
    ∑ p, transfer P f p ^ 2 ≤ 184320*Z^6*(∑ j, f j^2*radius w j) := by
  have hv := volume_pos L
  have he := hp.bound (growth s₀.width s₀.grid) f
  simp only [length_sq s₀.width] at he
  exact he.trans_eq (by field_simp; ring)

theorem Space.side (f : Site L → ℝ) :
    Duet.first (Loom.side w b Z f) ≤ 737280*Z^6*norm w f := by
  let a := transfer (fan w b Z) f
  let c := transfer (back w b Z) f
  have he (p) : (a p+c p)^2 ≤ 2*(a p^2+c p^2) := by
    nlinarith only [sq_nonneg (a p-c p)]
  have hv := volume_pos L
  simp only [Duet.first,Loom.side,div_pow,←sum_div,norm]
  field_simp
  refine (sum_le_sum (s:=univ) (fun p _ => he p)).trans ?_
  rw [←mul_sum,sum_add_distrib]
  unfold a c
  linarith only [s₀.bound s₀.forward f,s₀.bound s₀.backward f]

end Loom
end Moat
