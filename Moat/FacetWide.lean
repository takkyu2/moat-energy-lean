module

public import Moat.FacetBridge

/-! # The separated contribution at every radial level
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

theorem drift_le (f : Scales σ d p b) (ht : 0 < t) (L N : ℕ) :
    fee L N d t (Prism.motion d t) 0 ≤ wide L N d p t := by
  have hp := f.hp
  have hd := f.hd
  have hs : Prism.motion d t ≤ t/(d*p) := (min_le_right ..).trans
    (div_le_div_of_nonneg_left ht.le (by positivity)
      (mul_le_of_le_one_right hd.le (by linarith [f.hp'])))
  simp only [fee,wide,zero_mul,zero_div,add_zero]
  rw [mul_add]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have hm : 0 ≤ Prism.motion d t := by unfold Prism.motion;positivity
  gcongr
  norm_num

theorem separated (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hh : 0 < h) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ 12) (hL : 1 ≤ 4^j*h*L) (hN : (N:ℝ) ≤ 4^j*h*𝑉) :
    Charged (Side.residual ψ (keep M (far p)) σ Z) ψ (shell L (4^j*h))
      (2*(j+2)*wide L N d p (4^j*h)) := by
  have ht : 0 < 4^j*h := by positivity
  obtain ⟨Y,hy⟩ := padded_exists (L:=L) ht hj
  have h₁ := Prism.drift_charge hψ (free hM (far p)) f.hd f.hd' f.hσ ht hL hN hy.1.1
    (fun z hz k => gap_tiny k (hy.1.2.1 z hz))
  have h₂ := flat f hψ hM ht hL ht le_rfl hy (formMask L σ d - liftedMask L σ d)
    (fun _ hk _ hq => pair_error f ht (mem_shell.mp hk) (mem_shell.mp hq))
  rw [smear_sub] at h₂
  have h₃ := telescope f hψ hM ht hj hL hh hz j le_rfl hy
  refine (((h₁.increase (drift_le f ht L N)).gap h₂).gap h₃).increase ?_
  exact le_of_eq (by ring)

theorem wide_le (f : Scales σ d p b) (hdp : d ≤ p^3) (ht : 0 < t)
    (ha : 0 < a) (hat : p*a ≤ t) (L N : ℕ) :
    wide L N d p t ≤ localCost L N d a p t := by
  have hd := f.hd
  have hp := f.hp
  have hd₁ : d ≤ 1 := by linarith [f.hd']
  have hx : a*d ≤ t*p^2 := by
    linarith only [mul_le_mul_of_nonneg_left hdp ha.le,mul_le_mul_of_nonneg_right hat (sq_nonneg p)]
  rw [wide,localCost,mul_add,mul_add]
  apply add_le_add
  · have h : t/(d*p) ≤ t/(p*d^2) :=
      div_le_div_of_nonneg_left ht.le (by positivity) (by
        rw [mul_comm d p];exact mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hd.le hd₁ (by decide)) hp.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sqrt_nonneg _))
      (by positivity : 0 ≤ 10^18*√t)).trans ?_
    rw [show 10^18*√t*(t/(p*d^2)*√(volume L)) = 10^18*t*(√t/(p*d^2)*√(volume L)) by ring]
    gcongr <;> norm_num
  have hy : √t*(1/(d*p)) ≤ t*(√d/d^2/√a) := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,div_pow,sq_sqrt ht.le,sq_sqrt hd.le,sq_sqrt ha.le]
    field_simp
    linarith only [hx]
  rw [show 10^18*√t*(1/(d*p)*√N) = 10^18*(√t*(1/(d*p)))*√N by ring,
    show 10^32*t*(√d/d^2/√a*√N) = 10^32*(t*(√d/d^2/√a))*√N by ring]
  gcongr <;> norm_num

end Facet
end Moat
