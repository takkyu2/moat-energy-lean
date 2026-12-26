module

public import Moat.CrestMasks

/-! # Two separate costs with the broadened normal estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
theorem gain_good (hd : 0 < d) (t : ℝ) : 0 < gain d t :=
  factor_pos (by unfold broad; positivity) _

def charge (L N : ℕ) (d t a b : ℝ) :=
  10000000000000000*√t*(a*√(volume L)+b*gain d t*√N/d^2)

omit [NeZero L] in
theorem charge_add (L N : ℕ) (d t a b c e : ℝ) :
    charge L N d t a b + charge L N d t c e = charge L N d t (a+c) (b+e) := by
  unfold charge
  ring

theorem charge_mono (L N : ℕ) [NeZero L] (hd : 0 < d) (t : ℝ) (ha : a ≤ c) (hb : b ≤ e) :
    charge L N d t a b ≤ charge L N d t c e := by
  have hf := gain_good hd t
  unfold charge
  gcongr

theorem charge_nonneg (L N : ℕ) [NeZero L] (hd : 0 < d) (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ charge L N d t a b := by
  simpa [charge] using charge_mono L N hd t ha hb

theorem normal_part (hψ : State rep N ψ) (hd : 0 < d) (ht : 0 < t) (hr : 0 < r)
    (hz : Sized r Z) (T : Finset (Site L)) :
    2*((100000000000*r/d^2)^2 * (400*t*volume L*(gain d t)^2))/Z.card * occ ψ T ≤
      (10000000000000000*√t*(1*gain d t*√N/d^2))^2 := by
  have hv := volume_pos L
  have hx := hz.1
  have he := (sqrt_le_iff.mp hz.2.2).2
  have hf := gain_good hd t
  refine (mul_le_mul_of_nonneg_left (occ_le hψ T) (by positivity)).trans ?_
  rw [show 2*((100000000000*r/d^2)^2 * (400*t*volume L*(gain d t)^2))/Z.card =
    2*((100000000000*r/d^2)^2 * (400*t*(gain d t)^2))*(volume L/Z.card) by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (Nat.cast_nonneg _)).trans ?_
  simp only [div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  norm_num
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

variable {I J : Type} [Fintype I] [Fintype J] {M : Family L I J}

theorem averaged (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hz : Padded r Z)
    (W : VectorMask L I J)
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ envelope d t r l q) :
    Charged (bundle ψ M (smear Z W)) ψ (shell L t) (charge L N d t (cap d r) 1) := by
  intro S T hs ht'
  obtain ⟨hz,Y,hy⟩ := hz
  have hv := volume_pos L
  have hh : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ shell L (3*t) := fun k hk =>
    pushed (Z:=Z) (fun w h => ⟨(hz.2.1 w h).1.trans hrt,(hz.2.1 w h).2.trans hrt⟩) k (hs hk)
  have hu := weighted_smear (T:=T) (by positivity) hψ.unit hm hy W hh
    (fun l hl q hq => (hw l hl q (ht' hq)).trans (envelope_max hd hd' hr.le t l q))
    (fun q hq => (sum_le_sum (fun l hl => pow_le_pow_left₀
      (by positivity) (hw l hl q (ht' hq)) 2)).trans (envelope_sum hd hd' ht hL hr.le q))
  have ha := cap_nonneg d hr.le
  have hc := charge_nonneg L N hd t ha zero_le_one
  have hf := gain_good hd t
  have ho := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine hu.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (comm_cost ht hL ht' d r) (normal_part hψ hd ht hr hz T)).trans ?_) ho)
  rw [charge,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10000000000000000*√t*(cap d r * √(volume L)))*
    (10000000000000000*√t*(1*gain d t*√N/d^2)) by positivity]

end Crest
end Moat
