module

public import Moat.TariffMove

/-! # The true averaged complement belongs to the upper lattice estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tariff
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Fiber Moat.Sill
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}

def Shift (α δ ρ : ℝ) :=
  0 < δ ∧ 2*δ ≤ 1 ∧ 4*δ ≤ α ∧ 2*δ ≤ ρ

def Supported (α B w : ℝ) (f : Site L → ℝ) :=
  Across.UnitMask f ∧ ∀ k, f k ≠ 0 → Far α B w k

def loss (α B w : ℝ) (μ f : Site L → ℝ) (o : Bool) (k : Site L) :=
  (f k * rest μ band (low α B w) o k)^2 / toll α o k

theorem high_fit (hα : 0 < α) (hw : 0 < w) (hw' : w ≤ 1) (hd : Shift α δ ρ)
    (hf : Supported α B w f) (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (hh : ∀ q, μ q ≠ 0 → gap q 0 ≤ δ*w) (o : Bool) :
    Fiber.Fits true o (α/2) (B+1) w ρ (loss α B w μ f o) := by
  intro k
  have ht := toll_pos hα o k
  refine ⟨div_nonneg (sq_nonneg _) ht.le,fun hk => ?_⟩
  have h := hf.2 k (fun hn => hk (by simp [hn,loss]))
  obtain ⟨t,ht',he⟩ := extremal hp hm k (low α B w) o
  have hq : gap (k+t) k ≤ 2*(δ*w) := by
    rw [gap_comm]
    exact Patchwork.shift_size (hh t ht') k
  obtain ⟨h₁,h₂,h₃⟩ := nearby hw hw' hd.2.1 hd.2.2.1 hd.2.2.2 h hq o
  have hc : Far (α/2) (B+1) w k :=
    ⟨fun b => by linarith only [h.1 b,hα],by linarith only [h.2,hw]⟩
  refine ⟨far_turn hc o,jac o (k+t),band (k+t)/w,h₂,?_,?_⟩
  · rw [g_turn]
    exact h₃
  rw [loss,mul_pow]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) ((Screen.unit_sq (hf.1 k).1 (hf.1 k).2).trans
      (hf.1 k).2)) ht.le) ?_
  refine (div_le_div_of_nonneg_right he ht.le).trans_eq ?_
  rw [low,ite_eq_left h₁,amount,ite_eq_left rfl,g_turn,
    show jac false (turn o k) = jac o k by rfl,toll,max_eq_right (h.1 o)]
  unfold band
  ring

theorem high_area (h : Mesh L (α/2) (B+1) w ρ) (hs : Stable true (α/2) (B+1) η ρ)
    (hη : 0 < η) (hw : w ≤ 1) (hd : Shift α δ ρ)
    (hf : Supported α B w f) (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (hh : ∀ q, μ q ≠ 0 → gap q 0 ≤ δ*w) (o : Bool) :
    ∑ k, loss α B w μ f o k ≤ ((1/2+η)*phaseI)*w*Moat.volume L :=
  oriented h hs hη (high_fit (by linarith only [h.alpha]) h.width hw hd hf hp hm hh o)

end Tariff
end Moat
