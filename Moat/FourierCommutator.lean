module

public import Moat.FilterForm

/-! # Exact commutator in the total momentum variable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]

abbrev Ink (L : ℕ) := Wave (Bool × Site L)
def frequencies (g : I → Site L → ℝ) :=
  copy false (packets g)
def blend (g : I → Site L → ℝ) (q : Site L) (v : Site L → I → Ink L) (x : Site L) :=
  ∑ i, (g i q:ℂ) • v x i

theorem product_plane (k q x : Site L) :
    plane k x * plane q x = plane (k+q) x / (L:ℂ) := by
  rw [plane,plane,plane,phase_comm (k+q),phase_add,phase_comm x k,phase_comm x q]
  ring

theorem product_outer (k q x y : Site L) :
    outer k x y * outer q x y = (volume L : ℂ)⁻¹ * outer (k+q) x y := by
  rw [outer,outer,mul_mul_mul_comm,←map_mul,product_plane,product_plane,outer,volume,
    Complex.ofReal_pow,Complex.ofReal_natCast,map_div₀,map_natCast]
  ring

omit [Fintype I] in
theorem overlap_frequencies (g : I → Site L → ℝ) (x y : Site L) (i j : I) :
    overlap (frequencies g x i) (frequencies g y j) =
      ∑ q, 2 * outer q x y * ((g i q:ℂ) * (g j q:ℂ)) := by
  rw [frequencies,copy,copy,Color.flat_same,Fintype.card_bool,Nat.cast_ofNat,overlap,
    mul_sum]
  simp only [packets,packet,map_sum,mul_sum,sum_mul,map_mul,starRingEnd_self_apply,
    Complex.conj_ofReal]
  rw [sum_comm]
  conv => lhs; arg 2;ext a;rw [sum_comm]
  simp_rw [show ∀ k l z, (2:ℂ) * ((g i k * plane k x * conj (plane k z)) *
    (g j l * conj (plane l y) * plane l z)) =
      (2*(g i k:ℂ) * plane k x * g j l * conj (plane l y)) *
      (plane l z * conj (plane k z)) by intros;ring,←mul_sum,plane_orth']
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun q _ => by unfold outer;ring

theorem comm_packet (g : I → Site L → ℝ) (v : Site L → I → Ink L) (x y : Site L) :
    comm (frequencies g) v x y =
      ∑ q, 2 * outer q x y * ⟪blend g q v x, blend g q v y⟫_ℂ := by
  rw [comm]
  simp only [overlap_frequencies,sum_mul]
  conv => lhs;arg 2;ext i;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [blend,blend,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,mul_sum,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem comm_local (p : Site L → ℝ) (g : I → Site L → ℝ) (v : Site L → I → Ink L)
    (x y : Site L) :
    (packet p x y * comm (frequencies g) v x y).re =
      ∑ k, ∑ q, 2 / volume L * p k *
        (outer (k+q) x y * ⟪blend g q v x,blend g q v y⟫_ℂ).re := by
  rw [packet,comm_packet,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [←Complex.re_ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  have hh := product_outer k q x y
  rw [mul_assoc (p k:ℂ)]
  change ((p k:ℂ) * outer k x y * _).re = _
  congr 1
  rw [show (2:ℂ)/volume L * p k * (outer (k+q) x y *
    ⟪blend g q v x,blend g q v y⟫_ℂ) = (p k:ℂ) * ((volume L:ℂ)⁻¹ * outer (k+q) x y) *
    (2*⟪blend g q v x,blend g q v y⟫_ℂ) by ring,←hh]
  ring

theorem reorder {U V : Type} [Fintype U] [Fintype V] (f : U → U → V → V → ℝ) :
    ∑ x, ∑ y, ∑ k, ∑ q, f x y k q = ∑ k, ∑ q, ∑ x, ∑ y, f x y k q := by
  simpa only [Fintype.sum_prod_type] using sum_comm
    (s:=univ) (t:=univ) (f:=fun (x : U × U) (y : V × V) => f x.1 x.2 y.1 y.2)

theorem comm_eval (p : Site L → ℝ) (g : I → Site L → ℝ) (v : Site L → I → Ink L) :
    commForm (packet p) (frequencies g) v =
      2 / volume L * ∑ k, ∑ q, p k * ‖fourier (blend g q v) (k+q)‖^2 := by
  rw [commForm]
  simp_rw [comm_local]
  rw [reorder]
  simp_rw [←mul_sum,outer_form]
  simp only [mul_sum,mul_assoc]

end Localized
end Moat
