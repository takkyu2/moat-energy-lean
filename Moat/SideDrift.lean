module

public import Moat.SideCharge

/-! # Translating the two symmetrized factors inside a thin shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}

variable {M : Family L (CenterIndex d) (CenterIndex d)}


theorem panel_motion (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hk : k ∈ shell L t) {z : Site L} (hz : Tiny t z) :
    ∑ i : CenterIndex d, |panels σ i k - panels σ i (k+z)| ≤ 200 * cap d t := by
  have ha : Thin (3*t) k := (show height k ≤ t from mem_shell.mp hk).trans (by linarith)
  have hb : Thin (3*t) (k+z) := mem_shell.mp (pushed (Z:={z}) (t:=t)
    (fun w hw => by rw [mem_singleton.mp hw]; exact hz) k hk z (mem_singleton_self _))
  have hg : gap k (k+z) ≤ 4*t := (gap_comm ..).trans_le (gap_tiny k hz)
  unfold cap
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 200),le_min_iff]
  constructor
  · refine (sum_le_sum fun i _ => abs_sub ..).trans ?_
    rw [sum_add_distrib]
    linarith only [(panels_overlap σ hd).2 k,(panels_overlap σ hd).2 (k+z)]
  have he (i : CenterIndex d) :
      |panels σ i k - panels σ i (k+z)| ≤
      (hit (panels σ i k)+hit (panels σ i (k+z)))*(4*(4*t)/d) :=
    pay_hit (panel_step hσ hd hd' (good i)
      (le_trans (show height k ≤ _ from ha) (by linarith))
      (le_trans (show height (k+z) ≤ _ from hb) (by linarith)) hg)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [←sum_mul,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (count_panels σ hd k) (count_panels σ hd (k+z))) (by positivity)).trans ?_
  field_simp
  linarith only [hd']

theorem panel_drift (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hz : Sized t Z) :
    TotalBound (I := CenterIndex d) (shell L t) (drift Z (panels σ)) (200*cap d t) := by
  intro k hk
  unfold drift avg
  refine (sum_le_sum fun i _ =>
    average_error hz.1 (panels σ i k) (fun z => panels σ i (k+z))).trans ?_
  rw [←sum_div,sum_comm,div_le_iff₀ hz.1]
  exact (sum_le_card_nsmul _ _ _ (fun z h =>
    panel_motion hd hd' hσ ht hk (hz.2.1 z h))).trans_eq (by rw [nsmul_eq_mul,mul_comm])

omit [NeZero L] in
theorem form_drift (hz : 0 < (Z.card:ℝ)) (σ d : ℝ) :
    formMask L σ d - smear Z (formMask L σ d) =
      halfSum (tensor (drift Z (panels σ)) (panels σ))
        (reverseMask (tensor (drift Z (panels σ)) (panels σ))) := by
  funext i j k q
  simp only [Pi.sub_apply,smear_value,formMask,pattern,halfSum,tensor,reverseMask,drift,avg,rank,panels,
    ←sum_div,sum_add_distrib,←sum_mul,←mul_sum]
  field_simp
  ring

theorem drift_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) (hz : Sized t Z) :
    Charged (bundle ψ M (formMask L σ d - smear Z (formMask L σ d))) ψ (shell L t)
      (fee L N d t (cap d t) 0) := by
  have hf := panel_drift hd hd' hσ ht hz
  have hg : TotalBound (I:=CenterIndex d) (shell L t) (panels σ) 5 :=
    fun k _ => (panels_overlap σ hd).2 k
  have ha := cap_nonneg d ht.le
  rw [form_drift hz.1]
  have he := (tensor_price hψ hm hf hg (by positivity) (by norm_num)).mean
    (Priced.reverse (tensor_price hψ hm.flip hf hg (by positivity) (by norm_num)))
  refine (from_priced (by positivity) ht hL hn he).increase ?_
  simp only [fee,zero_mul,zero_div,add_zero]
  linarith only [mul_nonneg ha (mul_nonneg (sqrt_nonneg t) (sqrt_nonneg (volume L)))]

theorem near_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) (hz : Padded t Z) :
    Charged (bundle ψ M (formMask L σ d - smear Z (liftedMask L σ d))) ψ (shell L t)
      (fee L N d t (2*cap d t) 1) := by
  have hi := allowance_shift hψ hm hd hd' ht hL ht le_rfl hz
    (formMask L σ d - liftedMask L σ d)
    (fun _ hl _ hq => form_error hσ hd hd' ht.le (mem_shell.mp hl) (mem_shell.mp hq))
  rw [smear_sub] at hi
  exact ((drift_charge hψ hm hd hd' hσ ht hL hn hz.1).gap hi).increase
    (by rw [fee_add,zero_add,two_mul])

end Side
end Moat
