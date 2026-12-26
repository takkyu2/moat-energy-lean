module

public import Moat.ScreenLeak

/-! # Exact correspondence between the site average and the total-momentum cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Screen
open Moat.Spectral Moat.Record Moat.Cloud Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] {Z : Finset (Site L)}
    {a b t r d c : ℝ} {f g m : Site L → ℝ} {Q : I → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L}


def χ (Z : Finset (Site L)) (r : ℝ) := plateau Z (thick L r)

theorem packet_plane (f : Site L → ℝ) (x p : Site L) :
    ∑ y, packet f x y * plane p y = (f p:ℂ)*plane p x := by
  simp only [packet,sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc _ (conj _),mul_comm (conj _),←mul_sum,plane_orth']
  simp

theorem K_plane (hz : Admissible r Z) (x p : Site L) :
    ∑ y, (K Z (thick L r) x y:ℂ) * plane p y = (χ Z r p:ℂ)*plane p x := by
  unfold thick
  simp_rw [K_real hz.1 (disk_reflects L (10*r)),packet_plane]
  rfl

theorem K_leg (hz : Admissible r Z) (ψ : Wave (Site L)) (y k q : Site L) :
    ∑ x, (K Z (thick L r) x y:ℂ) • dyed (leg ψ x k q) =
      (χ Z r (k+q):ℂ) • dyed (leg ψ y k q) := by
  simp only [dyed,leg,map_smul,smul_smul,←sum_smul,K_swap Z (thick L r) _ y,
    product_plane,←mul_div_assoc,←sum_div,K_plane hz]

theorem atom_smooth (hz : Admissible r Z) (ψ : Wave (Site L)) (T : Tag L) (k q : Site L) :
    Spectral.atom ψ (smooth Z r T) k q = χ Z r (k+q)*Spectral.atom ψ T k q := by
  simp only [Spectral.atom,smooth_apply,sum_inner,inner_smul_left,Complex.conj_ofReal,Complex.re_sum,
    ←inner_smul_right]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [←Complex.re_sum,←inner_sum,K_leg hz,inner_smul_right,Complex.re_ofReal_mul]

theorem residue_eq (hz : Admissible r Z) (ψ : Wave (Site L)) (T : Tag L) (f : Site L → ℝ) :
    untouched ψ T Z r f = bill (Spectral.atom ψ T)
      (fun k q => (1-χ Z r (k+q))*rank f f k q) := by
  simp only [untouched,P,bill,atom_smooth hz,←sum_sub_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => by ring

theorem channel_add (f g : Site L → ℝ) (x : Site L) :
    channel (f+g) x = channel f x + channel g x := by
  funext i
  simp only [channel,Color.paint,packet,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
  split <;> ring

theorem put_add (T : Tag L) (f g : Site L → ℝ) : put (f+g) T = put f T + put g T := by
  funext x
  apply LinearMap.ext
  intro φ
  simp only [put,Pi.add_apply,LinearMap.add_apply,LinearMap.comp_apply,channel_add,
    raise_apply,map_add,add_smul,sum_add_distrib]

theorem smooth_plus (Z : Finset (Site L)) (r : ℝ) (T U : Tag L) :
    smooth Z r (T+U) = smooth Z r T + smooth Z r U := by
  funext x
  simp only [smooth,Pi.add_apply,smul_add,sum_add_distrib]

theorem test_eq (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (ha : 0 < a) :
    Test Z r b f g Q ha = smooth Z r (put (f+g) (V Z r b f g Q ha)) := by
  rw [put_add,smooth_plus,Test]

end Screen
end Moat
