module

public import Moat.YarrowResult
public import Moat.SkeinSplit

/-! # Fourier price of the sum of the two traces at the center
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cactus
open Moat.Chords Moat.Skein
variable {L : ℕ} [NeZero L] {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x k p q P v : Site L} {r s t σ ε a B : ℝ}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 750000

def column (V : 𝑲 → 𝑲 → 𝑲 → E) (P v : 𝑲) := ∑ k, V k (P-k) v

theorem product (k p x : 𝑲) :
    plane k x*plane p x = (L:ℂ)⁻¹ * plane (k+p) x := by
  rw [plane_move,plane,plane,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem sum_two (V : 𝑲 → 𝑲 → 𝑲 → E) (x j : 𝑲) :
    render (bulk V) (x,x-x,j-x) =
      (L:ℂ)⁻¹ • synth (fun P => synth (column V P) j) x := by
  rw [render_two]
  simp only [synth,column,smul_sum]
  conv => rhs;arg 2;ext P;rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  symm
  refine (Equiv.sum_comp (Equiv.addLeft k) _).symm.trans ?_
  simp only [show ∀ p : 𝑲, Equiv.addLeft k p = k+p from fun _ => rfl,add_sub_cancel_left]
  refine sum_congr rfl fun p _ => sum_congr rfl fun v _ => ?_
  rw [←mul_smul,←product,mul_smul]

theorem reflect (V : 𝑲 → 𝑲 → 𝑲 → E) (h : ∀ k p v, V k p v = V k v p) (x i j : 𝑲) :
    render (bulk V) (x,i-x,j-x) = render (bulk V) (x,j-x,i-x) := by
  simp only [render_two,smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun v _ => by
    rw [h,smul_comm (plane _ j)]

theorem measured (V : 𝑲 → 𝑲 → 𝑲 → Wave X) (h : ∀ k p v, V k p v = V k v p) :
    Yarrow.tracesCost (render (bulk V)) = 4/𝑽 * ∑ v, ∑ P, ‖column V P v‖^2 := by
  have hh (x j : 𝑲) : Yarrow.traceAt (two (render (bulk V)) x) x j =
      (2:ℂ) • ((L:ℂ)⁻¹ • synth (fun P => synth (column V P) j) x) := by
    rw [Yarrow.traceAt,two,two,reflect V h x j x,sum_two,two_smul]
  simp only [Yarrow.tracesCost,Cradle.size,hh,norm_smul,Complex.norm_ofNat,norm_inv,
    Complex.norm_natCast,mul_pow,←mul_sum,inv_pow]
  rw [sum_comm (f:=fun x j => ‖synth (fun P => synth (column V P) j) x‖^2)]
  simp_rw [synth_parseval]
  rw [sum_comm (f:=fun j P => ‖synth (column V P) j‖^2)]
  simp_rw [synth_parseval]
  rw [sum_comm (f:=fun P v => ‖column V P v‖^2),volume]
  ring

end Cactus
end Moat
