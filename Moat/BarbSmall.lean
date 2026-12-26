module

public import Moat.BarbBill

/-! # Choosing one profile and obtaining a symmetric trimer with the carrier rows removed
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Barb

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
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

open Offset Gauge TripleSquare

local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓩" => zed α B w
local notation "𝜺" => endpointAt w d
local notation "𝓢" => source α B w d
local notation "𝓖" => legs 𝑺 𝑫
variable {A a₁₀ : ℝ} {T : Duet.Kernel L}

local notation "𝑭" => Feather.row w (Feather.entry x α B w d)
local notation "𝑬" => Feather.error L x α B w d
local notation "𝑲" => kernel α B w d
local notation "𝑹" => reference α B w d
variable {β Z : ℝ}

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


theorem project (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i)
    (hz : LogShell.Constants β Z 256) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, Profile d ∧ LZ.B ≤ Balance.price d ∧ Balance.price d < LZ.B + ε ∧
      ∀ᶠ i in l, budget (P i) (X i) (A i) (Y i) (W i) d β Z ≤ ε * W i^3 := by
  let k := 270*Z^8+737280*Z^6
  have hk : 0 < k := by have := hz.pos; unfold k; positivity
  obtain ⟨d,hd,hl,hu,he⟩ := Feather.obtain_profile hx ha hb h (show 0 < min ε (ε/(2*k))
    by positivity)
  refine ⟨d,hd,hl,hu.trans_le (add_le_add le_rfl (min_le_left ..)),?_⟩
  obtain ⟨C,hC⟩ := tame hd
  have hc := eventual_tame hx (h.mono fun _ hi => hi.1.pos) hC
  have hf : Tendsto (fun i => 221184*C^6*wasteBound (A i) (Y i)) l (𝓝 0) := by
    have hj : Tendsto (fun i => 128000 / Y i) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
    simpa only [wasteBound,mul_zero,add_zero] using
      ((ha.const_mul 24000000).add hj).const_mul (221184*C^6)
  filter_upwards [h,hc,he,hf.eventually (ge_mem_nhds (half_pos hε)),
    hx.eventually (ge_mem_nhds (one_div_pos.mpr hz.pos))] with i hi hC' he' hf' hz'
  have hs := Loom.space hi.1 hi.2 hz ((le_div_iff₀ hi.1.pos).mpr
    ((mul_comm ..).trans_le ((le_div_iff₀ hz.pos).mp hz')))
  refine (bound hi.1 hs hC hC').trans (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg hi.1.width.le 3))
  have ht := (lt_div_iff₀ (by positivity : 0 < 2*k)).mp (he'.trans_le (min_le_right ..))
  unfold k at ht
  linarith only [ht,hf']

end Barb
end Moat
