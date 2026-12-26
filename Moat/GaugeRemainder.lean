module

public import Moat.GaugeMass
public import Moat.GaugeLeading
public import Moat.BalanceMain

/-! # The uniform diagonal remainder with the discrete leading logarithm subtracted
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gauge

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

def remainder (w : ℝ) (K : Site L) := row w K - mainTerm w (momentum K)
def constant (q : Momentum) (t : ℝ) := contact q t * finite q t
def residual (α B w : ℝ) (K : Site L) :=
  pick α B w contact K * remainder w K

theorem constant_eq (e : Arc) : onChart constant e = Balance.massChart e := by
  funext u
  rw [onChart,constant,contact,finite,Balance.massChart,mul_assoc]

theorem constant_integrable (e : Arc) : Integrable (onChart constant e) chartMeasure := by
  rw [constant_eq]
  exact Balance.mass_integrable e

theorem constant_total : Ribbon.total constant = 2*Balance.massive := by
  unfold Ribbon.total Balance.massive
  simp_rw [constant_eq]
  ring

theorem finite_size (h : Small x) (hq : q ∈ curve) (hj : x ≤ J q) (ht : |t| ≤ 2/x) :
    |finite q t| ≤ 1/x^5 := by
  have hx := h.pos
  have hh : |R q| ≤ 1/x^3 := by
    refine (finite_bound q hq (hx.trans_le hj)).trans ?_
    refine (div_le_div₀ (show 0 ≤ 1/x*(1/x) by positivity)
      (mul_le_mul h.residual (h.angular hj) (by positivity) (by positivity)) hx hj).trans_eq ?_
    field_simp
  have hd : x ≤ 2*π*J q := hj.trans (le_mul_of_one_le_left (hx.le.trans hj)
    (by linarith [pi_gt_three]))
  have hm : x ≤ t^2+2*cost q := by linarith only [hx,hj,J_le_cost q,sq_nonneg t]
  have hl := log_size h hm (mass_bound h ht (cost_le q))
  rw [finite,Melt.constantRow]
  refine (abs_sub ..).trans ?_
  rw [abs_div,abs_of_pos (hx.trans_le hd)]
  refine (add_le_add hh (div_le_div₀ (by positivity) hl hx hd)).trans ?_
  field_simp
  have hu : x^2 ≤ x := by simpa using h.mono (i:=1) (j:=2)
  linarith only [hu,h.size]

theorem remainder_diff (hL : 4 ∣ L) (h : Hit x L α B w e u K) :
    |remainder w K - finite (arc e u.1) u.2| ≤ x^16 := by
  rw [remainder,abs_le]
  constructor <;> linarith only [abs_le.mp (moving hL h),abs_le.mp (main_diff h),
    abs_le.mp (finite_diff h),h.mono (i:=17) (j:=30),h.mono (i:=17) (j:=31),
    h.drop (i:=16) (j:=17) (C:=3)]

theorem contact_site (h : Hit x L α B w e u K) :
    |contact (momentum K) (radialIndex w K)| ≤ 1 := by
  have hc := h.pos.trans_le (cell_pair h).left
  rw [contact,Z,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (radial_pos hc _).le (radial_le_one hc _)

theorem finite_hit (h : Hit x L α B w e u K) :
    |finite (arc e u.1) u.2| ≤ 1/x^5 :=
  finite_size h.toSmall h.params.mem h.lower (h.strip.trans (by
    linarith only [h.bound,show 2/x = 2*(1/x) by ring]))

theorem residual_accurate (x α B w : ℝ) (hL : 4 ∣ L) :
    Accurate x α B w (residual (L:=L) α B w) constant := by
  refine ⟨fun K hk => (contact_accurate x α B w L).1 K (left_ne_zero_of_mul hk),?_⟩
  intro e u K h
  have hx := h.pos
  have hh := remainder_diff hL h
  have hm := finite_hit h
  have hp := contact_site h
  rw [residual,pick_value h.support,constant]
  constructor
  · rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hp).trans ?_
    refine le_trans (b:=1/x^5+1) ?_ ?_
    · linarith only [hm,hh,h.cap 16,
        abs_sub_abs_le_abs_sub (remainder w K) (finite (arc e u.1) u.2)]
    field_simp
    have hl : x^5 ≤ x := by simpa using h.mono (i:=1) (j:=5)
    linarith only [h.mono (i:=5) (j:=10),hl,h.size]
  rw [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d from fun _ _ _ _ => by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hp hh (abs_nonneg _) zero_le_one)
    (mul_le_mul (cell_pair h).square hm (abs_nonneg _) (by positivity))).trans ?_
  rw [one_mul,show x^29*(1/x^5) = x^24 by field_simp]
  linarith only [h.mono (i:=16) (j:=24),h.drop (i:=10) (j:=16) (C:=2)]

end Gauge
end Moat
