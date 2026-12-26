module

public import Moat.WheelOverlap

/-! # Geometric summability of the angular weights and the inverse widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Wheel
open Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}

open Moat.Ladder


theorem growth {F : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i)
    (he : ∀ i, 4*F i ≤ 3*F (i+1)) (hm : ∀ i : Fin m, F i ≤ 1) :
    ∑ i : Fin m, F i ≤ 4 := by
  have hs (n : ℕ) : ∑ i ∈ range (n+1), F i ≤ 4*F n := by
    induction n with
    | zero => rw [sum_range_succ,sum_range_zero,zero_add];linarith only [hF 0]
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,he n]
  rw [Fin.sum_univ_eq_sum_range F]
  cases m with
  | zero => simp
  | succ n =>
    have hx : F n ≤ 1 := hm ⟨n,Nat.lt_succ_self n⟩
    linarith only [hx,hs n]

theorem width_next (d : ℝ) (i : ℕ) : width d (i+1) = 4*width d i := by
  rw [width,width,pow_succ',mul_assoc]

theorem sqrt_sum (hc : Cover d m) :
    ∑ i : Fin m, √(width d i) ≤ 4 := by
  refine growth (F:=fun i => √(width d i)) (fun _ => sqrt_nonneg _) ?_
    (fun i => (sqrt_le_sqrt (hc.top i)).trans_eq sqrt_one)
  intro i
  rw [width_next,Side.sqrt_next (width_pos hc.pos i)]
  linarith only [sqrt_nonneg (width d i)]

theorem fourth_sum (hc : Cover d m) :
    ∑ i : Fin m, √(√(width d i)) ≤ 4 := by
  refine growth (F:=fun i => √(√(width d i))) (fun _ => sqrt_nonneg _) ?_
    (fun i => (sqrt_le_sqrt ((sqrt_le_sqrt (hc.top i)).trans_eq sqrt_one)).trans_eq sqrt_one)
  intro i
  rw [width_next,Side.sqrt_next (width_pos hc.pos i),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : 4 ≤ 3*√(2:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)).trans_eq (mul_assoc ..)

theorem tail_sum (hd : 0 < d) (m : ℕ) :
    ∑ i : Fin m, √(d/width d i) ≤ 2 := by
  have hp : √(d/width d 0) ≤ 1 := (sqrt_le_sqrt
    ((div_le_one (width_pos hd 0)).mpr (by linarith only [width_base hd 0,hd]))).trans_eq sqrt_one
  have he (i : ℕ) : √(d/width d i) = 2*(√(d/width d i)-√(d/width d (i+1))) := by
    rw [width_next,sqrt_div hd.le,sqrt_div hd.le,Side.sqrt_next (width_pos hd i)]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun i => √(d/width d i))]
  calc
    _ = ∑ i ∈ range m, 2*(√(d/width d i)-√(d/width d (i+1))) := sum_congr rfl fun i _ => he i
    _ ≤ 2 := by
      rw [←mul_sum,sum_range_sub' (fun i => √(d/width d i))]
      linarith only [hp,sqrt_nonneg (d/width d m)]

def weight (d τ : ℝ) := √(√τ)+Spoke.angular d τ

theorem weight_sum (hc : Cover d m) :
    ∑ i : Fin m, weight d (width d i) ≤ 10 := by
  simp only [weight,Spoke.angular,sum_add_distrib]
  linarith only [fourth_sum hc,sqrt_sum hc,tail_sum hc.pos m]

theorem inverse (hr : 0 < r) (hw : 0 < w) (ht : 0 < τ) :
    τ/selected r w τ ≤ 1/r+√τ/w := by
  unfold selected
  rcases le_total (r*τ) (w*√τ) with he|he
  · rw [min_eq_left he,div_mul_eq_div_div_swap,div_self ht.ne']
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right he,show τ/(w*√τ)=√τ/w by field_simp;rw [sq_sqrt ht.le]]
  exact le_add_of_nonneg_left (by positivity)

theorem inverse_sum (hc : Cover d m) (hr : 0 < r) (hw : 0 < w) (hm : (m:ℝ)*w ≤ r) :
    ∑ i : Fin m, width d i / selected r w (width d i) ≤ 5/w := by
  refine (sum_le_sum (fun (i : Fin m) _ => inverse hr hw (width_pos hc.pos i))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div]
  have hx : (m:ℝ)*(1/r) ≤ 1/w := by field_simp;exact hm
  linarith only [hx,div_le_div_of_nonneg_right (sqrt_sum hc) hw.le,
    show (5:ℝ)/w=1/w+4/w by ring]

end Wheel
end Moat
