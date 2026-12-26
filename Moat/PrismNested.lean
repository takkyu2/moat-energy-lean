module

public import Moat.PrismDrift

/-! # Power gain on every isotropic scale of the dyadic comparison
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
open Moat.Crest
theorem near_charge (hψ : State rep N ψ) (hm : Free M)
    (hp : 0 < p) (hp' : p ≤ 1/100) (hdp : 10000*d ≤ p^8)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) (hz : Padded t Z) :
    Charged (bundle ψ M (formMask L σ d - smear Z (liftedMask L σ d))) ψ (shell L t)
      (charge L N d t (2*(p*√t/d)) 1) := by
  have hi := averaged hψ hm hp hp' hdp hd hd' ht hL ht le_rfl hz
    (formMask L σ d - liftedMask L σ d)
    (fun _ hl _ hq => Crest.form_error hσ hd hd' ht.le (mem_shell.mp hl) (mem_shell.mp hq))
  rw [smear_sub] at hi
  have hb := drift_charge hψ hm hd hd' hσ ht hL hn hz.1.1 (fun z hx k => gap_tiny k (hz.1.2.1 z hx))
  rw [show Side.fee L N d t (motion d t) 0 = charge L N d t (motion d t) 0
    from by simp [Side.fee,charge]] at hb
  have hd₂ : d ≤ p^2 := by
    linarith only [hd,hdp,pow_le_pow_of_le_one hp.le (show p ≤ 1 by linarith) (by decide : 2 ≤ 8)]
  have hd₃ := hb.increase (charge_mono L N hd t (motion_le hd ht hp hd₂) le_rfl)
  exact (hd₃.gap hi).increase
    (by rw [charge_add,zero_add,two_mul])

theorem relative_shift (hψ : State rep N ψ) (hm : Free M)
    (hp : 0 < p) (hp' : p ≤ 1/100) (hdp : 10000*d ≤ p^8)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hbr : b ≤ 4*r) (hz : Padded r Z) (hy : Sized b Y) :
    Charged (bundle ψ M
      (smear Z (liftedMask L σ d - smear Y (liftedMask L σ d)))) ψ (shell L t)
      (charge L N d t (p*√t/d) 1) :=
  averaged hψ hm hp hp' hdp hd hd' ht hL hr hrt hz _
    (fun _ hl _ hq => Crest.lifted_average hσ hd hd' hr.le hrt (mem_shell.mp hl) (mem_shell.mp hq)
      hy.1 (fun w hw => ⟨(hy.2.1 w hw).1.trans hbr,(hy.2.1 w hw).2.trans hbr⟩))

theorem adjacent (hψ : State rep N ψ) (hm : Free M)
    (hp : 0 < p) (hp' : p ≤ 1/100) (hdp : 10000*d ≤ p^8)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrb : r ≤ b) (hbt : b ≤ t) (hbr : b ≤ 4*r) (hz : Padded r Z) (hy : Padded b Y) :
    Charged (bundle ψ M (smear Y (liftedMask L σ d) - smear Z (liftedMask L σ d))) ψ
      (shell L t) (charge L N d t (2*(p*√t/d)) 2) := by
  rw [smear_difference]
  refine ((relative_shift hψ hm hp hp' hdp hd hd' hσ ht hL (hr.trans_le hrb) hbt
    (by linarith) hy hz.1).subtract
    (relative_shift hψ hm hp hp' hdp hd hd' hσ ht hL hr (hrb.trans hbt) hbr hz hy.1)).increase ?_
  rw [charge_add]
  exact charge_mono _ _ hd t (by linarith) (by norm_num)

theorem nested (hψ : State rep N ψ) (hm : Free M)
    (hp : 0 < p) (hp' : p ≤ 1/100) (hdp : 10000*d ≤ p^8)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (ht : 0 < t) (ht' : t ≤ 12) (hL : 1 ≤ t*L)
    (hh : 0 < h) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ t) (hy : Padded (4^j*h) Y) :
    Charged (bundle ψ M (smear Y (liftedMask L σ d) - smear Z (liftedMask L σ d))) ψ
      (shell L t) (charge L N d t (2*(j+1)*(p*√t/d)) (2*(j+1))) := by
  induction j generalizing Y with
  | zero =>
    rw [pow_zero,one_mul] at hj hy
    simpa using adjacent hψ hm hp hp' hdp hd hd' hσ ht hL hh le_rfl hj
      (by linarith) hz hy
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj hy
    have h₀ : 0 < 4^j*h := by positivity
    have h₁ : 4^j*h ≤ t := by linarith
    obtain ⟨X,hx⟩ := padded_exists (L:=L) h₀ (h₁.trans ht')
    have he := adjacent hψ hm hp hp' hdp hd hd' hσ ht hL h₀ (by linarith) hj le_rfl hx hy
    refine (he.gap (ih h₁ hx)).increase ?_
    rw [charge_add]
    exact charge_mono _ _ hd t (by push_cast;linarith) (by push_cast;linarith)

theorem nested_charge (hψ : State rep N ψ) (hm : Free M)
    (hp : 0 < p) (hp' : p ≤ 1/100) (hdp : 10000*d ≤ p^8)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hn : (N:ℝ) ≤ h*volume L) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ 12) :
    Charged (bundle ψ M (formMask L σ d - smear Z (liftedMask L σ d))) ψ (shell L (4^j*h))
      (charge L N d (4^j*h) (4*(j+1)*(p*√(4^j*h)/d)) (4*(j+1))) := by
  have ht : 0 < 4^j*h := by positivity
  have he : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hl := hL.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L))
  have hn' := hn.trans (mul_le_mul_of_nonneg_right he (volume_pos L).le)
  obtain ⟨Y,hy⟩ := padded_exists (L:=L) ht hj
  have h₀ := near_charge hψ hm hp hp' hdp hd hd' hσ ht hl hn' hy
  have h₁ := nested hψ hm hp hp' hdp hd hd' hσ ht hj hl hh hz j le_rfl hy
  refine (h₀.gap h₁).increase ?_
  rw [charge_add]
  exact charge_mono _ _ hd _ (by linarith only [show 0 ≤ (j:ℝ)*(p*√(4^j*h)/d) by positivity])
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])

end Prism
end Moat
