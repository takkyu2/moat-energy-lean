module

public import Moat.PlumeShift
public import Moat.PlumeRate

/-! # The entire reference coefficient in the completed square for every fixed coupling
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plume

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open Offset Gauge
variable {a₀ A v : ℝ} {U : Duet.Kernel L}
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W T : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]

variable {S : ι → ℝ}

theorem coefficient (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop) (hr : Tendsto T l (𝓝 0))
    (ht : Tendsto (fun i => |log (1/W i)| * T i) l (𝓝 0))
    (hs : ∀ᶠ i in l, 0 < S i)
    (hz : Tendsto (fun i => (S i^2/W i^2)/2-log (1/W i)) l (𝓝 0))
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧
      4 ∣ P i ∧ 1/Y i ≤ T i ∧ 4*A i ≤ T i^2) (hd : Profile d) (b : ℝ) :
    Tendsto (fun i => shifted (P i) (A i) (Y i) (W i) (S i) d b) l
      (𝓝 (-Balance.price d / phaseI^2 - contactD / 2 * b)) := by
  have hi := phaseI_pos
  have he : Tendsto (fun i => S i^2/W i^2*T i) l (𝓝 0) := by
    have hu := ((hz.mul hr).add ht).const_mul 2
    rw [mul_zero,zero_add,mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [h] with i h'
    have h₁ := h'.1
    have h₂ := log_nonneg ((one_le_div h₁.width).mpr (h₁.high.trans (h₁.cap 800)))
    rw [abs_of_nonneg h₂]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := rates hr he (Eventually.of_forall fun i => by positivity) h
  have h₄ := Offset.mf2 hx ha hb ht h hd
  have h₅ := trace_limit hx ha hb (h.mono fun _ hi => ⟨hi.1,hi.2.1⟩) hd
  have h₆ := (h₂.mul (h₁.sub_const phaseI)).div_const phaseI
  have h₇ := ((((hz.const_mul phaseI).sub h₃).sub h₆).sub h₄).sub ((h₅.const_mul b).div_const 2)
  have h₈ := h₇.div (h₁.pow 2) (by positivity)
  simp only [sub_self,mul_zero,zero_div,zero_sub] at h₈
  rw [show -Balance.price d / phaseI^2 - contactD / 2 * b =
      (-Balance.price d - b * (contactD * phaseI^2) / 2) / phaseI^2 by field_simp]
  apply h₈.congr'
  filter_upwards [h,hs,h₁.eventually (Ioi_mem_nhds hi)] with i hi' hs' hn
  exact (shift_eq hi'.1 hs' hn d b).symm

end Plume
end Moat
