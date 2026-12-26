module

public import Moat.OffsetMF2

/-! # Joint finite part of the full massive square at an arbitrary smooth profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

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

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W T : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


theorem width_zero (hx : Tendsto X l (𝓝 0))
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i)) :
    Tendsto W l (𝓝 0) := by
  have hh := hx.pow 800
  rw [zero_pow (by decide : 800 ≠ 0)] at hh
  exact squeeze_zero' (h.mono fun _ hi => hi.width.le) (h.mono fun _ hi => hi.high) hh

theorem eventual_tame (hx : Tendsto X l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < X i)
    (ht : Tame C d) : ∀ᶠ i in l, C ≤ 1/X i := by
  have hc : 0 < C := zero_lt_one.trans_le ht.one
  filter_upwards [hp,hx.eventually (ge_mem_nhds (one_div_pos.mpr hc))] with i hi he
  exact (le_div_iff₀ hi).mpr ((mul_comm ..).trans_le ((le_div_iff₀ hc).mp he))

theorem excess_zero (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop) (hw : Tendsto W l (𝓝 0)) (hd : Profile d) (C : ℝ) :
    Tendsto (fun i => excess (X i) (A i) (Y i) (W i) C d) l (𝓝 0) := by
  have hz : Tendsto (fun i => 128000 / Y i) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
  have hh := (ha.const_mul 24000000).add hz
  have he := (error_zero hx ha hb (Balance.mixed_integrable hd.test)).div_const 2
  simpa only [excess,tail,wasteBound,mul_zero,zero_div,add_zero] using
    he.add ((((hx.const_mul (10^56)).add (hh.const_mul (368640*C^6))).add
      (hw.const_mul (42467328*C^8))).div_const 2)

theorem mf2 (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop) (ht : Tendsto (fun i => |log (1/W i)| * T i) l (𝓝 0))
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧
      4 ∣ P i ∧ 1/Y i ≤ T i ∧ 4*A i ≤ T i^2) (hd : Profile d) :
    Tendsto (fun i => cost3 (P i) (A i) (Y i) (W i) d - phaseI*log (1/W i))
      l (𝓝 (Balance.price d)) := by
  obtain ⟨C,hC⟩ := tame hd
  have hs := h.mono fun _ hi => hi.1
  have he := excess_zero hx ha hb (width_zero hx hs) hd C
  have hc := eventual_tame hx (hs.mono fun _ hi => hi.pos) hC
  have hh : Tendsto (fun i => cost3 (P i) (A i) (Y i) (W i) d -
      Gauge.diagonal (P i) (A i) (Y i) (W i)) l (𝓝 (Balance.off d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [h,hc] with i hi hiC
    exact (Real.norm_eq_abs _).trans_le (correction hi.2.1 hi.1 hd hC hiC)
  have hj := (Gauge.diagonal_limit hx ha hb ht h).add hh
  rw [Balance.price]
  refine hj.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  ring

end Offset
end Moat
