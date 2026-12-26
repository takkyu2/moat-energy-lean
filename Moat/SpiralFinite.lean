module

public import Moat.SpiralRemainder

/-! # A lower bound valid for every canonical hard-core state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spiral
set_option exponentiation.threshold 3000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across
open Moat.Opposite Moat.Screen

variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)} {x y d w t : ℝ}


theorem reach (ht : 0 < t) (hu : t ≤ 1) :
    ∃ j : ℕ, 3 ≤ 4^j*t ∧ 4^j*t ≤ 12 ∧ ∀ n : ℕ, 3 ≤ 4^n*t → j ≤ n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/t) (by norm_num : (1:ℝ) < 4)
  have hex : ∃ j : ℕ, 3 ≤ 4^j*t := ⟨n,((div_lt_iff₀ ht).mp hn).le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_,fun _ => Nat.find_min' hex⟩
  have hh : ∀ j, Nat.find hex = j → 4^j*t ≤ 12 := by
    rintro (_|j) hj
    · rw [pow_zero,one_mul]; linarith only [hu]
    have hl := not_le.mp (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [pow_succ',mul_assoc]
    linarith only [hl]
  exact hh _ rfl

theorem lower (hψ : State .hard N ψ) (e : Fit L N j d w)
    (hl : 1 ≤ d^2*w*L) (hj : 3 ≤ 4^j*height d w) :
    height d w ^ 2 * N < kinetic ψ := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  have h := e.toWidths
  have hN : 0 < (N:ℝ) := by rw [e.density]; positivity
  obtain ⟨n,hn,hu,hm⟩ := reach h.start_pos (h.grow.trans (e.span.trans (h.sq.trans h.one)))
  have hnj := hm j (hj.trans (mul_le_mul_of_nonneg_left h.le (by positivity)))
  have hn' : Fit L N n d w := ⟨h,e.density,(mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hnj) 1) hw.le).trans e.length⟩
  have hp := parameters h e.density hl hn
  have hb := balance h e.density hl hj e.length
  have hg : (N:ℝ) ≤ start d w*volume L := e.density.trans_le
    (mul_le_mul_of_nonneg_right (h.grid.trans h.le) hv.le)
  by_contra! he
  obtain ⟨φ,_,hk,ha,hs⟩ := Wheel.reduction hψ hp h.narrow hg hu hb hnj he
  have hc : height d w * √(d^2)*volume L = N/10^450 := by
    rw [height,sqrt_sq hd.le,e.density]; ring
  linarith only [hN,hc,hs,loss_le hn' (hk.le.trans he),fee_le hn' (hk.le.trans he) ha]

end Spiral
end Moat
