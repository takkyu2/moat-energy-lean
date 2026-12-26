module

public import Moat.PrismBar

/-! # A power saving in the commutator, without changing the normal estimate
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
variable {I J : Type} [Fintype I] [Fintype J] {M : Family L I J}
open Moat.Crest

theorem cap_square (hd : 0 < d) (ht : 0 < t) :
    cap d t ≤ √t/d := by
  have ha := sqrt_pos.mpr ht
  rcases le_total d (√t) with h|h
  · exact (min_le_left ..).trans ((le_div_iff₀ hd).mpr (by simpa))
  apply (min_le_right ..).trans
  rw [div_le_div_iff₀ (by positivity) hd]
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √t*d)
  nlinarith only [he,congrArg (· * d) (sq_sqrt ht.le)]

theorem smaller (ht : 0 < t) (hV : 0 ≤ v) :
    8 * ((10^13*p*cap d t)^2*(t*v)) ≤
      (10000000000000000*√t*(p*cap d t*√v))^2 := by
  simp only [mul_pow,sq_sqrt ht.le,sq_sqrt hV]
  linarith only [show 0 ≤ p^2*cap d t^2*t*v by positivity]

theorem sharp (hψ : State rep N ψ) (hm : Free M)
    (n : Narrow d t p) (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hz : Padded r Z)
    (W : VectorMask L I J)
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ envelope d t r l q) :
    Charged (bundle ψ M (smear Z W)) ψ (shell L t) (charge L N d t (p*cap d t) 1) := by
  intro S T hs ht'
  obtain ⟨Y,hy,hY⟩ := tight hz
  have hz := hz.1
  have hv := volume_pos L
  have hh : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ shell L (3*t) := fun k hk =>
    pushed (Z:=Z) (fun w h => ⟨(hz.2.1 w h).1.trans hrt,(hz.2.1 w h).2.trans hrt⟩) k (hs hk)
  have hu := localized (T:=T) (by positivity) (by positivity) hψ.unit hm hy W hh
    (fun P l hl q hq he => (hw l hl q (ht' hq)).trans
      (bound n hr hrt hl (ht' hq) ((hY l P q he).trans (by linarith))))
    (fun P => bars ht n.small.1 hL n.small.2.2 P d)
    (fun q hq => (sum_le_sum (fun l hl => pow_le_pow_left₀
      (by positivity) (hw l hl q (ht' hq)) 2)).trans (envelope_sum hd hd' ht hL hr.le q))
  have ha := mul_nonneg n.hp.le (cap_nonneg d ht.le)
  have hc := charge_nonneg L N hd t ha zero_le_one
  have hf := gain_good hd t
  have ho := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine hu.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (smaller ht hv.le) (normal_part hψ hd ht hr hz T)).trans ?_) ho)
  rw [charge,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10000000000000000*√t*(p*cap d t * √(volume L)))*
    (10000000000000000*√t*(1*gain d t*√N/d^2)) by positivity]

theorem averaged (hψ : State rep N ψ) (hm : Free M)
    (hp : 0 < p) (hp' : p ≤ 1/100) (hdp : 10000*d ≤ p^8)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hz : Padded r Z)
    (W : VectorMask L I J)
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ envelope d t r l q) :
    Charged (bundle ψ M (smear Z W)) ψ (shell L t) (charge L N d t (p*√t/d) 1) := by
  by_cases hc : √t*p ≤ d
  · refine (sharp hψ hm ⟨hd,ht,hp,hp',hdp,hc⟩ hd hd' ht hL hr hrt hz W hw).increase
      (charge_mono L N hd t ?_ le_rfl)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (cap_square hd ht) hp.le
  refine (Crest.averaged hψ hm hd hd' ht hL hr hrt hz W hw).increase
    (charge_mono L N hd t ?_ le_rfl)
  exact (min_le_left ..).trans ((le_div_iff₀ hd).mpr (by linarith only [hc]))

end Prism
end Moat
