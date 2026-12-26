module

public import Moat.TulipOne

/-! # Center the diagonal and exchange sums on the true total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tulip
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H α B σ : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E} {z : Quill.Size}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑾" => Cress.weight p w
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y

def score (Y : Bool → Site L → E) (g : Bool → Site L → ℝ) :=
  ∑ ζ, ∑ o, g o ζ*‖fourier (Y o) ζ‖^2

def part (z : Quill.Size) (p : ℝ) (o : Bool) (ζ : Site L) :=
  normAvg z.w (Cress.value z p o ζ)

def across (σ p w : ℝ) (o : Bool) (ζ v k : Site L) :=
  2*Cress.weight p w o v*Cress.weight p w o k*PairLog.propagator σ k (ζ-v-k) v

def cross (σ p w : ℝ) (o : Bool) (ζ : Site L) :=
  (∑ v, ∑ k, across σ p w o ζ v k)/(w*𝑉^2)

theorem center (f : Site L → Site L → ℝ) :
    ∑ v, ∑ P, f P v = ∑ ζ, ∑ v, f (ζ-v) v := by
  rw [sum_comm (f:=fun ζ v => f (ζ-v) v)]
  exact sum_congr rfl fun v _ => (Equiv.sum_comp (Equiv.subRight v) (fun P => f P v)).symm

theorem total (f : Site L → Site L → Site L → ℝ) :
    PairLog.total f = ∑ ζ, ∑ v, ∑ k, f k (ζ-v-k) v := by
  rw [PairLog.regroup,center]

theorem three {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [sum_comm (f:=fun c a => ∑ b, f a b c)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem axis (hs : Active θ z.w Y) (hw : z.w ≤ 1/4) (ht : θ ≤ 1/8)
    (hp : 0 < p) (hn : 0 < n) (hw' : 0 < z.w) :
    Lime.bill (Cress.net z) (Flax.model p z.w n Y) =
      z.w/(8*n^2)*score Y (part z p) := by
  have hv := volume_pos L
  rw [Lime.bill,center,score]
  simp only [mul_sum]
  refine sum_congr rfl fun ζ _ => ?_
  simp only [square hs hw ht hp hn,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  simp only [part,normAvg,sum_div,sum_mul,mul_sum,Cress.value]
  refine sum_congr rfl fun v _ => ?_
  field_simp;ring

theorem trade (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (hp : 0 < p) (hn : 0 < n) (hw' : 0 < w) (σ : ℝ) :
    2*Lime.exchange σ 𝑹 𝑹 = w/(8*n^2)*score Y (cross σ p w) := by
  have hv := volume_pos L
  rw [Lime.exchange,total,score]
  simp only [add_sub_cancel,show ∀ ζ v k : Site L, ζ-v-k+v=ζ-k by intros;abel,
    product hs hw ht hp hn,sum_mul,mul_sum]
  refine sum_congr rfl fun ζ _ => ?_
  rw [three]
  refine sum_congr rfl fun o _ => ?_
  simp only [cross,sum_div,sum_mul,mul_sum,across]
  refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => ?_
  field_simp;ring

end Tulip
end Moat
