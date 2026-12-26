module

public import Moat.SlantDrift

/-! # An aligned low-shell residual with the tangential gain retained
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Crest
variable {M : Family L (CenterIndex d) (CenterIndex d)}

theorem low (j : ℕ) (f : Setup d (4^j*h) p a u S T)
    (hψ : State rep N ψ) (hM : Free M) (hσ : σ^2 = 1)
    (hm : FitsWidth L h m) (hn : FitsWidth L a n) (hpa : p*a ≤ h)
    (hp' : p ≤ 1) (hdp : d ≤ p^2) (hN : (N:ℝ) ≤ 4^j*h*𝑉) :
    |rect (Side.residual ψ M σ (box L u m n)) S T| ≤
      (j+2:ℝ)*(bill ψ T d a (4^j*h)*√(occ ψ S)) := by
  have ht : 4^j*h ≤ 1 := by nlinarith only [f.small,f.hd,f.hd']
  have hh : p*a ≤ 4^j*h := hpa.trans
    (le_mul_of_one_le_left hm.pos.le (one_le_pow₀ (by norm_num)))
  have h₁ := drift f hψ hM hσ (hm.scale j ht) hn hh hp' hdp hN
  have h₂ := average f hψ hM (hm.scale j ht) hn hh le_rfl
    (formMask L σ d - liftedMask L σ d)
    (fun _ hl _ hq => Crest.form_error hσ f.hd f.hd' f.ht.le (mem_shell.mp hl) (mem_shell.mp hq))
  have h₃ := ladder f hψ hM hσ hm hn hpa j le_rfl
  rw [rect_bundle_sub] at h₁
  rw [smear_sub,rect_bundle_sub] at h₂
  rw [test,test] at h₃
  rw [Side.residual,rect_bundle_sub,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

end Slant
end Moat
