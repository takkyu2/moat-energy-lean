module

public import Moat.TubeTaylor
public import Moat.ScatterTrial

/-! # A one-dimensional lower bound on each vertical fiber of each chart
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Tube
open Moat.Contour
variable {B : ℕ} [NeZero B] {i j : ZMod B}
    {e : Arc} {z u v x y t β δ K r a b w M : ℝ}

open Atlas
variable {τ : ℝ}

def portion (e : Arc) (δ M w : ℝ) (i j : ZMod B) :=
  if tag (node i) (node j) = e then Scatter.weight δ (M*w) w (i,j) else 0

omit [NeZero B] in
theorem portion_nonneg (e : Arc) (δ M w : ℝ) (i j : ZMod B) : 0 ≤ portion e δ M w i j := by
  rw [portion]
  split
  · exact Scatter.positive ..
  · exact le_rfl

namespace Frame
variable (s : Frame B β K r τ M w)
include s

theorem price (hz : z ∈ core β) (hu : u ∈ cut K)
    (hx : |node i-(arc e z).1| ≤ Atlas.step B)
    (hy : |node j-((arc e z).2+w*scale e z*u)| ≤ Atlas.step B) :
    r/cost (arc e z) * profile u ≤ portion e (margin β) M w i j := by
  have h₁ := s.x_error hx
  have h₂ := s.y_error hz hu hy
  have hh := tag_eq e s.beta hz h₁ (h₂.trans s.thin')
  have h₃ := s.sine_bounds hz h₂
  have he : Duet.band (i,j) = g (node i,node j) := node_band s.box _
  have hs : Scatter.Low (margin β) (M*w) (i,j) :=
    ⟨h₃.1,by rw [he];exact s.band_width hz hu hx hy⟩
  have hc := cost_pos e (Set.Ioo_subset_Ioc_self (core_sub s.beta hz))
  have hj : 0 < Scatter.jac (i,j) := s.pos.trans_le hs.1
  have hw := s.thickness
  have hp := s.rho
  rw [portion,ite_eq_left hh,Scatter.weight,ite_eq_left hs,profile,div_mul_div_comm,
    mul_one,div_le_div_iff₀ (by positivity) (by positivity),he]
  have hv := pow_le_pow_left₀ (abs_nonneg _) (s.symbol hz hu hx hy) 2
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt hc.le] at hv
  have hk : 4*π*Scatter.jac (i,j) ≤ (1+τ)*cost (arc e z) := by
    rw [cost,Scatter.jac]
    exact le_trans (mul_le_mul_of_nonneg_left h₃.2 (by positivity : 0 ≤ 4*π)) (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (add_le_add hv
    (mul_le_mul_of_nonneg_left hk (sq_nonneg w))) hp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (s.loss u) (mul_nonneg (sq_nonneg w) hc.le)]

theorem vertical (hK : r*π ≤ ∫ t in cut K, profile t)
    (hz : z ∈ core β) (hx : |node i-(arc e z).1| ≤ Atlas.step B) :
    (r^2 * w * (2*π)^2 * π) * integrand e z ≤
      |(tangent e z).1| * (Atlas.step B * ∑ j, portion e (margin β) M w i j) := by
  have hp := mul_pos s.thickness (s.scale_pos e hz)
  have hc := cost_pos e (Set.Ioo_subset_Ioc_self (core_sub s.beta hz))
  have hj := s.pos.trans_le (s.active e hz)
  have ht := profile_sum (a := (arc e z).2) (b := w*scale e z)
    (c := r/cost (arc e z)) hK (div_nonneg s.rho.le hc.le) hp.ne'
    (fun _ hu => s.vertical_mem e hz hu) (portion_nonneg e (margin β) M w i)
    (fun _ hu _ hy => s.price hz hu hx hy)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  rw [abs_of_pos hp,horizontal_area e (core_sub s.beta hz),integrand,scale]
  have hs := sqrt_pos.mpr hc
  field_simp
  linear_combination -(r^2*w*Contour.density z) * sq_sqrt hc.le

theorem chart (hK : r*π ≤ ∫ t in cut K, profile t) (e : Arc) :
    (r^2 * w * (2*π)^2 * π) * (∫ z in core β, integrand e z) ≤
      Atlas.step B * ∑ i : ZMod B, (Atlas.step B * ∑ j, portion e (margin β) M w i j) := by
  rw [←integral_const_mul]
  have hf : IntegrableOn (integrand e) (core β) := (invroot_bounds e).1.mono_set (core_sub s.beta)
  exact Atlas.compare (φ := fun z => (arc e z).1) (φ' := fun z => (tangent e z).1)
    measurableSet_Icc (hf.const_mul _)
    (fun _ hz => (tangent_deriv e (core_sub s.beta hz)).1)
    (horizontal_inj e s.beta) (fun _ hz => s.center_mem e hz)
    (fun i => mul_nonneg (step_pos _).le (sum_nonneg fun _ _ => portion_nonneg ..))
    (fun _ hz _ hx => s.vertical hK hz hx)

omit s in
theorem combine (B : ℕ) [NeZero B] (δ M w : ℝ) :
    (∑ e, Atlas.step B * ∑ i : ZMod B, (Atlas.step B * ∑ j, portion e δ M w i j)) =
      (Atlas.step B)^2 * ∑ p : Site B, Scatter.weight δ (M*w) w p := by
  have he (e) : (∑ i : ZMod B, ∑ j, portion e δ M w i j) =
      ∑ p : Site B, portion e δ M w p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Site B => portion e δ M w p.1 p.2)).symm
  simp only [←mul_sum,he]
  rw [sum_comm,sq,←mul_assoc]
  simp [portion]

theorem total (hK : r*π ≤ ∫ t in cut K, profile t)
    (hβ : r*phaseI ≤ π * ∑ e : Arc, ∫ z in core β, integrand e z) :
    volume B * (w*(r^3 * phaseI)) ≤
      ∑ p : Site B, Scatter.weight (margin β) (M*w) w p := by
  have he := sum_le_sum (s := univ) (fun e _ => s.chart hK e)
  rw [combine,←mul_sum] at he
  have hw := s.thickness
  have hc : r^3*w*(2*π)^2*phaseI ≤
      (Atlas.step B)^2 * ∑ p : Site B, Scatter.weight (margin β) (M*w) w p := by
    refine le_trans ?_ he
    linarith only [mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ r^2*w*(2*π)^2)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (step_pos B))
  refine le_trans (le_of_eq ?_) hc
  rw [volume,←mul_assoc,←mul_pow,width]
  ring

end Frame
end Tube
end Moat
