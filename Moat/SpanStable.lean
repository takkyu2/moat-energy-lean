module

public import Moat.SpanRim

/-! # Stable inversion of the two shells for anisotropic errors in the total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


theorem rim_any (hr : 0 < r) (ht : t ≤ r^2) (hk : Thin t k) (hl : Thin t l)
    (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hτ : 0 < τ) (hτ' : τ ≤ r)
    (hp : dist τ (k+l) (k'+l') ≤ τ^2/100)
    (ha : 0 < a) (hk' : Thin a k') (hl' : Thin a l') :
    |s l'.2| ≤ 10^12*r + 100*a/r := by
  have he := components hτ hp
  have hx := he.1.trans (show τ^2/100 ≤ r^2 by nlinarith only [hτ,hτ'])
  have hy := he.2.trans (show τ^2/100/τ ≤ r/100 by field_simp;linarith only [hτ'])
  rw [add_comm k' l'] at hx hy
  exact rim hr ht hk hl hu hv hx hy ha hl' hk'

theorem stable (ht : 0 ≤ t) (ht' : 10^24*t ≤ τ^2) (hk : Thin t k) (hl : Thin t l)
    (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hτ : 0 < τ) (hτ' : τ ≤ r) (hr' : r ≤ 16*τ)
    (hk' : Thin t k') (hl' : Thin t l') (hp : dist τ (k+l) (k'+l') ≤ t) :
    Fit (10^22*t/τ) k l k' l' := by
  have hr := hτ.trans_le hτ'
  have ht₀ : t ≤ r^2 := by nlinarith only [ht',hτ',hτ,ht]
  have ht₁ : 10^8*(10^15*t) ≤ r^2 := by nlinarith only [ht',hτ',hτ,ht]
  have h₀ : |s l'.2| ≤ 10^14*τ := by
    refine (rim_any hr ht₀ hk hl hu hv hτ hτ' (hp.trans (by linarith)) (by positivity : 0 < r^2)
      (hk'.trans ht₀) (hl'.trans ht₀)).trans ?_
    field_simp
    linarith only [hr',hτ]
  let v := k+l + -k'
  have hv' : dist τ v l' ≤ 2*t := by
    have hd := dist_rotate hτ.le (k+l) (k'+l') (-k')
    rw [add_right_comm k' l' (-k'),add_neg_cancel,zero_add] at hd
    exact hd.trans (by linarith)
  have ha := slide hτ h₀ (by linarith : 2*t ≤ τ^2) hv'
  have he : t ≤ 10^15*t := by linarith
  have hb : Thin (10^15*t) v := by
    change height l' ≤ t at hl'
    change height v ≤ _
    linarith only [ha,hl',ht]
  have hc := fit (ht.trans he) ht₁ (hk.trans he) (hl.trans he) hr hu hv
    (hk'.trans he) hb (by unfold v;abel)
  refine (hc.shift l').enlarge ?_
  exact (add_le_add (div_le_div_of_nonneg_left (by positivity) hτ hτ')
    (gap_le hτ (hτ'.trans (hv.ge.trans (s_range _))) hv')).trans
    (by rw [←add_div];exact div_le_div_of_nonneg_right (by linarith) hτ.le)

end SpanPair
end Moat
