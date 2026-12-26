module

public import Moat.FeatherNorm
public import Moat.FeatherPoint
public import Moat.FeatherApprox

/-! # The endpoint marginal converges in the weighted square needed for its repair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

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

open Offset

def error (L : ℕ) [NeZero L] (x α B w : ℝ) (d : Momentum → ℝ) :=
  expense w (row w (entry (L:=L) x α B w d))

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


theorem endpoint_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i) (hd : Profile d) :
    Tendsto (fun i => error (P i) (X i) (A i) (Y i) (W i) d) l (𝓝 (amount d)) := by
  obtain ⟨C,hC⟩ := tame hd
  have hc := eventual_tame hx (h.mono fun _ hi => hi.1.pos) hC
  have hs : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i ∧ Tame (1/X i) d :=
    (h.and hc).mono fun _ hi => ⟨hi.1.1,hi.1.2,hC.mono hi.2⟩
  have hh : Tendsto (fun i => ∫ D, sample (W i)
        (loadRow (W i) (row (W i) (entry (L:=P i) (X i) (A i) (Y i) (W i) d))) D) l
      (𝓝 (∫ D, bill d D)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun D => 8*bill (fun v => |d v|) D)
      (hs.mono fun _ hi => (sample_integral hi.1.width _).1.aestronglyMeasurable)
      (hs.mono fun _ hi => Eventually.of_forall (bound hi.2.1 hi.1 hi.2.2))
      ((abs_test hd).const_mul 8) (Eventually.of_forall (weighted_limit hx ha hb hs))
  exact (hh.div_const ((2*π)^2)).congr' (h.mono fun _ hi => normalization hi.1.width _)

theorem obtain_profile (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, Profile d ∧ LZ.B ≤ Balance.price d ∧ Balance.price d < LZ.B + ε ∧
      ∀ᶠ i in l, error (P i) (X i) (A i) (Y i) (W i) d < ε := by
  obtain ⟨d,hd,he,hl,hu⟩ := approach (half_pos hε)
  exact ⟨d,hd,hl,by linarith only [hu,hε],(endpoint_limit hx ha hb h hd).eventually
    (gt_mem_nhds (he.trans_lt (half_lt_self hε)))⟩

end Feather
end Moat
