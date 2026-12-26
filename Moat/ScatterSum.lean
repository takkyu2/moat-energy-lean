module

public import Moat.ScatterPrice

/-! # The logarithmic normalization on a finite torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Scatter
open Moat.Atlas Moat.Weave
variable {B : ℕ} [NeZero B] {p k : Site B} {i j : ZMod B}
    {r K δ C ε U h D x y a b u : ℝ}

def allowed (C U h D : ℝ) (p : Site B) (i j : ZMod B) :=
  h ≤ |node i| ∧ |node i| ≤ D ∧ |node j| ≤ C*|node i| ∧ U < |Duet.band (other p i j)|

def line (C U h D : ℝ) (p : Site B) (i j : ZMod B) :=
  if allowed C U h D p i j then 1 / price p i j else 0

def raw (C U h D : ℝ) (p k : Site B) :=
  line C U h D p (k-Duet.tip B).1 (k-Duet.tip B).2

def total (C U h D : ℝ) (p : Site B) := ∑ k, raw C U h D p k

omit [NeZero B] in
theorem line_pos (C U h D : ℝ) (p : Site B) (i j : ZMod B) : 0 ≤ line C U h D p i j := by
  rw [line,price,toll]
  unfold Weave.dispersion
  split <;> positivity

theorem total_eq (C U h D : ℝ) (p : Site B) :
    total C U h D p = ∑ i, ∑ j, line C U h D p i j := by
  have he := Equiv.sum_comp (Equiv.subRight (Duet.tip B))
    (fun k : Site B => line C U h D p k.1 k.2)
  rw [Fintype.sum_prod_type (fun k : Site B => line C U h D p k.1 k.2)] at he
  exact he

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

theorem vertical (hp : Low δ U p) (hi : h ≤ |node i|) (hi' : |node i| ≤ D)
    (hu : u ∈ Atlas.cut K) (hj : |node j - pivot p i u| ≤ step B) :
    r/(node i)^2 * profile u ≤ line C U h D p i j := by
  have hy := s.pivot_node hp hi hu hj
  have ha : allowed C U h D p i j := ⟨hi,hi',hy,s.vertical_high hp hi hi' hu hj⟩
  have hx : 0 < (node i)^2 := sq_pos_of_ne_zero (abs_pos.mp (s.hpos.trans_le hi))
  have hv : 0 < price p i j := (by positivity : 0 < node i^2/4).trans_le (s.lower p hi' hy)
  rw [line,ite_eq_left ha,profile,div_mul_div_comm,mul_one,
    div_le_div_iff₀ (by positivity) hv,one_mul,mul_comm _ (u^2+1)]
  exact s.upper hp hi hi' hu hj

theorem fiber (hK : r*π ≤ ∫ t in Atlas.cut K, profile t)
    (hp : Low δ U p) (i : ZMod B) :
    r^2 * π * reciprocal h D i ≤ jac p * (step B * ∑ j, line C U h D p i j) := by
  rw [reciprocal]
  split
  · rename_i hx
    have hi := s.hpos.trans_le hx.1
    have hj := s.axis.trans_le hp.1
    have hr := s.rho
    have ht := profile_sum (a := base p i / sin (node p.2))
      (b := -|node i| / sin (node p.2)) (c := r/(node i)^2)
      hK (by positivity) (div_ne_zero (neg_ne_zero.mpr hi.ne') (s.sine_ne hp))
      (fun _ hu => s.pivot_mem hp hx.1 hx.2 hu) (line_pos C U h D p i)
      (fun _ hu _ h => s.vertical hp hx.1 hx.2 hu h)
    rw [abs_div,abs_neg,abs_abs] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hj.le)
    change _ ≤ |sin (node p.2)| * _
    have hh : 0 < |sin (node p.2)| := hj
    rw [←sq_abs (node i)]
    field_simp
    exact le_of_eq (by ring)
  · rw [mul_zero]
    exact mul_nonneg (jac_nonneg _) (mul_nonneg (step_pos _).le (sum_nonneg fun _ _ => line_pos ..))

theorem total_lower (hK : r*π ≤ ∫ t in Atlas.cut K, profile t)
    (hp : Low δ U p) {L : ℝ} (hL : r*L ≤ 2*log (D/(4*h))) :
    r^4 * L * volume B ≤ 4*π*jac p * total C U h D p := by
  have hr := s.rho
  have hb : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  have hl := Atlas.log_total hr s.small s.mesh s.span s.Dsmall
  have h₁ : r^2*L ≤ step B * ∑ i : ZMod B, reciprocal h D i :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left hL hr.le]) hl
  have h₂ := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => s.fiber hK hp i)) (step_pos B).le
  simp only [←mul_sum,←total_eq] at h₂
  have hx : r^4 * L * π ≤ step B * (jac p * (step B * total C U h D p)) := by
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ r^2*π)]) h₂
  rw [step] at hx
  have hv := mul_le_mul_of_nonneg_right hx (sq_nonneg (B:ℝ))
  rw [volume]
  apply le_of_mul_le_mul_left _ pi_pos
  convert hv using 1
  · ring
  · field_simp;ring

end Range
end Scatter
end Moat
