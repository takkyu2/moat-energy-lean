module

public import Moat.SkeinPad
public import Moat.SkeinPosition

/-! # The two position tables are the inverse transforms of the physical coefficients
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {r e : ℝ} {S : Finset (Site L)}

theorem flat_sum (k p x y : Site L) (v : E) :
    (∑ q, wave (k,p,q) (x,y-x,0) • (conj (plane q 0) • v)) =
      plane (k-p) x • plane p y • v := by
  simp only [wave,smul_smul,←sum_smul]
  rw [←shift_one]
  have he (q : Site L) : plane k x * (plane p (y-x)*plane q 0) * conj (plane q 0) =
      plane k x * plane p (y-x) * (plane q 0*conj (plane q 0)) := by ring
  simp only [he,←mul_sum,plane_orth,ite_true,mul_one]

theorem render_one (F : Site L → Site L → E) (x y : Site L) :
    render (pad F) (x,y-x,0) = ∑ k, plane k x • ∑ p, plane p y • F k p := by
  simp only [render,pad,Fintype.sum_prod_type (α₁:=Site L),flat_sum,smul_sum]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  exact sum_congr rfl fun p _ => Equiv.sum_comp (Equiv.subRight p)
    (fun k => plane k x • plane p y • F k p)

theorem render_two (V : Site L → Site L → Site L → E) (x y z : Site L) :
    render (bulk V) (x,y-x,z-x) =
      ∑ k, plane k x • ∑ p, plane p y • ∑ q, plane q z • V k p q := by
  simp only [render,bulk,Fintype.sum_prod_type (α₁:=Site L),shift_two,smul_sum,smul_smul]
  rw [swap_sum]
  conv => rhs;rw [swap_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    Equiv.sum_comp (Equiv.subRight (p+q))
      (fun k => (plane k x * (plane p y*plane q z)) • V k p q)

def remove (H : Site L → X → ℂ) (k : Site L) : Module.End ℂ (Wave X) :=
  ∑ x, conj (plane k x) • lower (H x)
def put (H : Site L → X → ℂ) (k : Site L) : Module.End ℂ (Wave X) :=
  ∑ x, plane k x • raise (H x)

theorem remove_apply (H : Site L → X → ℂ) (k : Site L) (v : Wave X) :
    remove H k v = fourier (fun x => lower (H x) v) k := by
  simp only [remove,fourier,LinearMap.sum_apply,LinearMap.smul_apply]

theorem put_apply (H : Site L → X → ℂ) (k : Site L) (v : Wave X) :
    put H k v = ∑ x, plane k x • raise (H x) v := by
  simp only [put,LinearMap.sum_apply,LinearMap.smul_apply]

theorem put_adj (H : Site L → X → ℂ) (k : Site L) (v u : Wave X) :
    ⟪put H k v,u⟫_ℂ = ⟪v,remove H k u⟫_ℂ := by
  simp only [put_apply,remove_apply,fourier,sum_inner,inner_smul_left,
    raise_adj,inner_sum,inner_smul_right]

end Skein
end Moat
