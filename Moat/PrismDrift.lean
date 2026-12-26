module

public import Moat.PrismCharge

/-! # A first-order estimate for angular motion of unsmeared detectors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Prism

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}

def motion (d t : ℝ) := min 1 (t/d)

theorem panel_motion (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hk : k ∈ shell L t) {z : Site L} (hz : gap (k+z) k ≤ 4*t) :
    ∑ i : CenterIndex d, |panels σ i k - panels σ i (k+z)| ≤ 400 * motion d t := by
  have ha : Thin (6*t) k := (show height k ≤ t from mem_shell.mp hk).trans (by linarith)
  have hb : Thin (6*t) (k+z) := le_trans (change_g (k+z) k) (by
    linarith only [ht,hz,show height k ≤ t from mem_shell.mp hk])
  have hg : gap k (k+z) ≤ 8*t := by rw [gap_comm]; linarith
  unfold motion
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 400),le_min_iff]
  constructor
  · refine (sum_le_sum fun i _ => abs_sub ..).trans ?_
    rw [sum_add_distrib]
    linarith only [(panels_overlap σ hd).2 k,(panels_overlap σ hd).2 (k+z)]
  have he (i : CenterIndex d) :
      |panels σ i k - panels σ i (k+z)| ≤
      (hit (panels σ i k)+hit (panels σ i (k+z)))*(4*(8*t)/d) :=
    pay_hit (panel_step hσ hd hd' (good i)
      (le_trans (show height k ≤ _ from ha) (by linarith))
      (le_trans (show height (k+z) ≤ _ from hb) (by linarith)) hg)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [←sum_mul,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (count_panels σ hd k) (count_panels σ hd (k+z))) (by positivity)).trans ?_
  field_simp
  norm_num

theorem panel_drift (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hz : 0 < (Z.card:ℝ)) (hh : ∀ z ∈ Z, ∀ k, gap (k+z) k ≤ 4*t) :
    TotalBound (I := CenterIndex d) (shell L t) (drift Z (panels σ)) (400*motion d t) := by
  intro k hk
  unfold drift avg
  refine (sum_le_sum fun i _ =>
    average_error hz (panels σ i k) (fun z => panels σ i (k+z))).trans ?_
  rw [←sum_div,sum_comm,div_le_iff₀ hz]
  exact (sum_le_card_nsmul _ _ _ (fun z h =>
    panel_motion hd hd' hσ ht hk (hh z h k))).trans_eq (by rw [nsmul_eq_mul,mul_comm])


theorem drift_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) (hz : 0 < (Z.card:ℝ)) (hh : ∀ z ∈ Z, ∀ k, gap (k+z) k ≤ 4*t) :
    Charged (bundle ψ M (formMask L σ d - smear Z (formMask L σ d))) ψ (shell L t)
      (fee L N d t (motion d t) 0) := by
  have hf := panel_drift hd hd' hσ ht hz hh
  have hg : TotalBound (I:=CenterIndex d) (shell L t) (panels σ) 5 :=
    fun k _ => (panels_overlap σ hd).2 k
  have ha := show 0 ≤ motion d t by unfold motion; positivity
  rw [form_drift hz]
  have he := (tensor_price hψ hm hf hg (by positivity) (by norm_num)).mean
    (Priced.reverse (tensor_price hψ hm.flip hf hg (by positivity) (by norm_num)))
  refine (from_priced (by positivity) ht hL hn he).increase ?_
  simp only [fee,zero_mul,zero_div,add_zero]
  linarith only [mul_nonneg ha (mul_nonneg (sqrt_nonneg t) (sqrt_nonneg (volume L)))]


theorem motion_le (hd : 0 < d) (ht : 0 < t) (hp : 0 < p) (hdp : d ≤ p^2) :
    motion d t ≤ p*√t/d := by
  rcases le_total (√t) p with hh|hh
  · refine (min_le_right ..).trans (div_le_div_of_nonneg_right ?_ hd.le)
    exact (sq_sqrt ht.le).symm.trans_le (by rw [sq];gcongr)
  refine (min_le_left ..).trans ((le_div_iff₀ hd).mpr ?_)
  rw [one_mul]
  exact hdp.trans (by rw [sq];gcongr)

end Prism
end Moat
