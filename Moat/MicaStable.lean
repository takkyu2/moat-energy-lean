module

public import Moat.MicaResponse

/-! # A simultaneous stability radius with polynomial dependence on the arc cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Fiber
variable {H ρ η α B a b x y u v z : ℝ} {m n : ℕ}


theorem point_shift (h : 16 ≤ H) (hr : 0 ≤ ρ) (hr' : H*ρ ≤ 1)
    (ha : |a|+1 ≤ H) (hx : |x-a| ≤ ρ) (hy : |y-a| ≤ ρ) : Pair H ρ 1 x y := by
  have hp : ρ ≤ 1 := by linarith only [hr',mul_le_mul_of_nonneg_right h hr,hr]
  exact Pair.point (by linarith) hr
    (by linarith only [abs_sub_abs_le_abs_sub x a, hx, hp, ha])
    (by linarith only [abs_sub_abs_le_abs_sub y a, hy, hp, ha])
    (by linarith only [abs_sub_le x a y,hx,hy,abs_sub_comm y a])

theorem keep (h : 16 ≤ H) (hr : H*ρ ≤ 1) (ha : 2 ≤ H*a) (hx : |x-a| ≤ ρ) :
    1 ≤ H*x := by
  linarith only [hr,ha,mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (by linarith : 0 ≤ H)]

theorem stable (o : Bool) (h : 16 ≤ H) (hr : 0 ≤ ρ) (hr' : H*ρ ≤ 1)
    (hα : 2 ≤ H*α) (hB : B+1 ≤ H) (hη : H^45*ρ ≤ η) :
    Fiber.Stable o α B η ρ := by
  intro a b x y u v z ha ha' hb hx hy hu hv hz
  have hp : 0 < H := by linarith
  have hh : 1 ≤ H := by linarith
  have ha₁ : 2 ≤ H*a := hα.trans (by gcongr)
  have ha₀ : 0 < a := pos_of_mul_pos_right (by linarith only [ha₁] : 0 < H*a) hp.le
  have hu₁ := keep h hr' ha₁ hu
  have hv₁ := keep h hr' ha₁ hv
  have hu₀ : 0 < u := pos_of_mul_pos_right (zero_lt_one.trans_le hu₁) hp.le
  have ha₂ : |a|+1 ≤ H := by rw [abs_of_pos ha₀]; linarith
  have hb₂ : |b|+1 ≤ H := by linarith
  have he (x : ℝ) : |x-x| ≤ ρ := by rwa [sub_self,abs_zero]
  have pa := point_shift h hr hr' ha₂ (he a) hu
  have pb := point_shift h hr hr' hb₂ (he b) hz
  have px := point_shift h hr hr' ha₂ hx hu
  have py := point_shift h hr hr' hb₂ hy hz
  have hv' := point_shift h hr hr' ha₂ hu hv
  have hg := Pair.product (by linarith : 2 ≤ H) hr hv'
    (both h hr pa pb px py (by linarith) (keep h hr' ha₁ hx) hu₁ o)
  have hq : |u * amount o a b x y - v * amount o u z u z| ≤ H^37*ρ := hg.2.2
  rw [diag o hu₀] at hq
  have hd : z^2+4*π*u ≤ H^7 :=
    (le_abs_self _).trans (denominator_pair h hr pa pb).2.1
  have hm : H^37*ρ ≤ v * (η * (1/(z^2+4*π*u))) := by
    rw [←mul_assoc,←div_eq_mul_one_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hp
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ H^37*ρ)) hp.le).trans ?_
    rw [←mul_assoc H v]
    exact (le_of_eq (by ring : H*(H^37*ρ*H^7) = H^45*ρ)).trans
      (hη.trans (le_mul_of_one_le_left (le_trans (by positivity) hη) hv₁))
  rw [major,mul_add]
  linarith only [le_abs_self (u * amount o a b x y - v * part o (4*π*u) z),hq,hm]

end Mica
end Moat
