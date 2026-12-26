module

public import Moat.EdgeTube

/-! # Enlarging and then cutting the two legs with no transition-layer loss
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace EdgeMask
open MeasureTheory Moat.Contour
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Cloud
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}

def expand (Z : Finset (Site L)) (d : ℝ) (f : Site L → ℝ) (k : Site L) :=
  f k*radial Z d k

def expense : ℝ := 1024*(1024*10*10)*smoothCost

theorem expense_pos : 0 < expense := by
  have := smoothCost_pos
  unfold expense
  positivity

theorem expand_unit (Z : Finset (Site L)) (d : ℝ) (hf : UnitMask f) :
    UnitMask (expand Z d f) :=
  unit_mul hf (radial_unit Z d)

theorem expand_regular (h : Pane.Frame (d/16) Z)
    (hf : Jet.Smooth d (1024*10*10) (fun _ => True) f) :
    Jet.Smooth d expense (fun _ => True) (expand Z d f) :=
  hf.mul (smooth h) (by linarith only [h.1])

theorem expand_cut (h : Pane.Frame (d/16) Z) (ht : t ≤ d/4) (f : Site L → ℝ) :
    cut (shell L t) (expand Z d f) = cut (shell L t) f := by
  funext k
  rw [cut,cut]
  split
  next hk => rw [expand,inner h (le_trans (mem_shell.mp hk) ht),mul_one]
  rfl

theorem expand_zero (h : Pane.Frame (d/16) Z) (f : Site L → ℝ) (hk : d ≤ height k) :
    expand Z d f k = 0 := by rw [expand,outer h hk,mul_zero]

theorem supported (L : ℕ) [NeZero L] (hα : 0 < α) (B w : ℝ) :
    Tariff.Supported α B w (cut (shell L (B*w)) (remote α)) := by
  refine ⟨(remote_unit α).cut,fun k hk => ?_⟩
  rw [cut] at hk
  split at hk
  next h => exact ⟨remote_live hα hk,mem_shell.mp h⟩
  contradiction

omit [NeZero L] in
theorem axial_cos (hq : height q ≤ d) (h : |Chords.s q.2| ≤ η/2)
    (hd : d ≤ η/2) (he : η ≤ 1/2) : |Chords.c q.1| ≤ η := by
  have hx : |Chords.c q.1+Chords.c q.2-1| ≤ d := hq
  have hc := le_trans (le_abs_self _) (c_range q.1)
  have hy := le_trans (le_abs_self _) (c_range q.2)
  have ha := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ha
  have hi : -(1/2) ≤ Chords.c q.2 := by linarith only [hd,he,hc,abs_le.mp hx]
  have hu := (abs_nonneg _).trans h
  have h₀ : η^2 ≤ η := Screen.unit_sq (by linarith) (by linarith)
  have hv := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ Chords.c q.2 + 1/2 by linarith)
  rw [abs_le]
  constructor <;> linarith only [ha,h₀,hv,cs q.2,abs_le.mp hx,hd,hy,hu]

theorem axial (h : Pane.Frame (d/16) Z) (ht : 0 < t) (ht' : 2*t ≤ α/4)
    (ht₀ : 2*t ≤ η/2) (hd : d ≤ η/2) (he : η ≤ 1/2)
    (hk : expand Z d (tip t o) k ≠ 0) :
    jac o k ≤ α/4 ∧ jac o k ≤ η ∧ |Chords.c (turn o k).1| ≤ η := by
  have ha : jac o k ≤ 2*t := le_of_not_gt fun hi =>
    (left_ne_zero_of_mul hk) (tip_off ht hi.le)
  have hv := ha.trans ht₀
  refine ⟨ha.trans ht',by linarith only [hv,ht₀,ht],axial_cos ?_ hv hd he⟩
  rw [turn_height]
  exact le_of_not_gt fun hi => hk (expand_zero h _ hi.le)

end EdgeMask
end Moat
