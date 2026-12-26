module

public import Moat.ScreenMove

/-! # Splitting the momentum cutoff into two lists without Fourier decay estimates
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


open Moat.Across Moat.Chords Moat.Aperture

theorem one_layer (Z : Finset (Site L)) (f : Site L → ℝ) (k l : Site L) :
    (∑ i, Cloud.base Z (k-i)*f (l+i)) / Z.card = Cloud.avg Z f (k+l) := by
  unfold Cloud.base Cloud.avg
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  congr 1
  exact sum_bij' (fun i _ => k-i) (fun z _ => k-z)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => mem_filter.mpr ⟨mem_univ _,by simpa using h⟩)
    (fun _ _ => by abel) (fun _ _ => by abel) (fun _ _ => by congr 1;abel)

theorem layers (Z Y : Finset (Site L)) (j : ℕ) (k l : Site L) :
    (∑ i, soften Z (Cloud.base Z) j (k-i)*Cloud.base Y (l+i)) / Z.card =
      soften Z (Cloud.base Y) (j+1) (k+l) := by
  induction j generalizing k with
  | zero => exact one_layer Z _ k l
  | succ j ih =>
    change (∑ i, Cloud.avg Z (soften Z (Cloud.base Z) j) (k-i)*Cloud.base Y (l+i)) / Z.card =
      Cloud.avg Z (soften Z (Cloud.base Y) (j+1)) (k+l)
    simp only [Cloud.avg,div_mul_eq_mul_div,sum_mul]
    rw [←sum_div,sum_comm,sum_div _ _ (Z.card:ℝ)]
    simp_rw [sub_right_comm k _ _,ih]
    congr 1
    exact sum_congr rfl fun z _ => by rw [sub_add_eq_add_sub]

def front (Z : Finset (Site L)) (m : Site L → ℝ) (i k : Site L) :=
  soften Z (Cloud.base Z) 3 (k-i) * m k / √(Z.card:ℝ)

def back (Z : Finset (Site L)) (r : ℝ) (m : Site L → ℝ) (i k : Site L) :=
  Cloud.base (thick L r) (k+i) * m k / √(Z.card:ℝ)

theorem split_exact (Z : Finset (Site L)) (r : ℝ) (f g : Site L → ℝ) (k l : Site L) :
    χ Z r (k+l)*f k*g l = ∑ i, front Z f i k * back Z r g i l := by
  unfold χ plateau
  rw [←layers Z _ 3]
  simp only [front,back,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [sum_mul,div_mul_eq_mul_div,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem swap_exact (hz : Admissible r Z) (ψ : Wave (Site L)) (T : Tag L)
    (f g m : Site L → ℝ) :
    P ψ (smooth Z r (put f T)) g m =
      ∑ i, P ψ (put (back Z r m i) T) f (front Z g i) :=
  transfer hz ψ T f g m _ _ (split_exact Z r g m)

theorem base_total (Y : Finset (Site L)) : ∑ k, Cloud.base Y k = (Y.card:ℝ) := by
  simp [Cloud.base]

theorem soft_total (hz : 0 < (Z.card:ℝ)) (j : ℕ) :
    ∑ k, soften Z (Cloud.base Z) j k = (Z.card:ℝ) := by
  induction j with
  | zero => exact base_total Z
  | succ j ih =>
    simp only [soften,Cloud.avg,←sum_div]
    rw [sum_comm]
    have hh (z : Site L) : ∑ k, soften Z (Cloud.base Z) j (k-z) = (Z.card:ℝ) :=
      ((Equiv.subRight z).sum_comp (soften Z (Cloud.base Z) j)).trans ih
    simp_rw [hh]
    rw [sum_const,nsmul_eq_mul,mul_div_cancel_right₀ _ hz.ne']

theorem unit_sq {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) : x^2 ≤ x := by
  rw [sq]
  exact mul_le_of_le_one_right hx hh

theorem soft_norm (hz : 0 < (Z.card:ℝ)) (j : ℕ) :
    ∑ k, (soften Z (Cloud.base Z) j k)^2 ≤ (Z.card:ℝ) :=
  (sum_le_sum (s:=univ) fun k _ => unit_sq (soften_unit Z (base_unit Z) j k).1
    (soften_unit Z (base_unit Z) j k).2).trans_eq (soft_total hz j)

theorem front_sq (hz : Admissible r Z) (m : Site L → ℝ) (k : Site L) :
    ∑ i, (front Z m i k)^2 ≤ (m k)^2 := by
  have he := hz.2.1
  simp only [front,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div,←sum_mul]
  rw [div_le_iff₀ he,mul_comm (m k ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_trans (le_of_eq ((Equiv.subLeft k).sum_comp (fun u => (soften Z (Cloud.base Z) 3 u)^2)))
    (soft_norm he 3)

theorem back_sq (hz : Admissible r Z) (m : Site L → ℝ) (k : Site L) :
    ∑ i, (back Z r m i k)^2 ≤ 4000000*(m k)^2 := by
  have he := hz.2.1
  have hc := hz.2.2.2
  rw [frac,frac,←mul_div_assoc,div_le_div_iff_of_pos_right (volume_pos L)] at hc
  simp only [back,div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div,←sum_mul]
  rw [div_le_iff₀ he,mul_right_comm 4000000]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans (le_of_eq (Equiv.sum_comp (Equiv.addLeft k)
    (fun u => (Cloud.base (thick L r) u)^2))) ?_
  exact (sum_le_sum fun i _ => unit_sq (base_unit (thick L r) i).1
    (base_unit (thick L r) i).2).trans ((base_total _).trans_le hc)

theorem back_area (hz : Admissible r Z) (m : Site L → ℝ) :
    ∑ i, area (back Z r m i) ≤ 4000000*area m := by
  unfold area
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun k _ => back_sq hz m k

theorem back_mass (hz : Admissible r Z) (ψ : Wave (Site L)) (m : Site L → ℝ) :
    ∑ i, Spectral.mass ψ (back Z r m i) ≤ 4000000*Spectral.mass ψ m := by
  rw [sum_mass,Spectral.mass,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (back_sq hz m k) (sq_nonneg _)

end Screen
end Moat
