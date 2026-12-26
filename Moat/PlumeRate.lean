module

public import Moat.PlumePair

/-! # Logarithmically amplified errors of the pair integrals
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

omit [l.IsCountablyGenerated] in
theorem amplified {F G : ι → ℝ} {z : ℝ} (ht : Tendsto (fun i => |G i| * T i) l (𝓝 0))
    (hf : ∀ᶠ i in l, |F i-z| ≤ 224*T i) :
    Tendsto (fun i => G i*(F i-z)) l (𝓝 0) := by
  have he := ht.const_mul 224
  rw [mul_zero] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hf] with i hi
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans_eq (by ring)

omit [l.IsCountablyGenerated] in
theorem rates (ht : Tendsto T l (𝓝 0)) (hz : Tendsto (fun i => S i*T i) l (𝓝 0))
    (hs : ∀ᶠ i in l, 0 ≤ S i)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧
      4 ∣ P i ∧ 1/Y i ≤ T i ∧ 4*A i ≤ T i^2) :
    Tendsto (fun i => norm (P i) (A i) (Y i) (W i)) l (𝓝 phaseI) ∧
    Tendsto (fun i => S i*(norm (P i) (A i) (Y i) (W i)-phaseI)) l (𝓝 0) ∧
    Tendsto (fun i => S i*(share (P i) (A i) (Y i) (W i) false-phaseI/2)) l (𝓝 0) := by
  have hn : ∀ᶠ i in l, |norm (P i) (A i) (Y i) (W i) - phaseI| ≤ 224*T i ∧
      |share (P i) (A i) (Y i) (W i) false-phaseI/2| ≤ 224*T i := by
    filter_upwards [h] with i hi
    obtain ⟨hi,_,hc,ha⟩ := hi
    have hr := (one_div_nonneg.mpr hi.range.le).trans hc
    exact ⟨(normalization hi hr ha).trans (lead_rate hi hc),
      (half_energy hi hr ha false).trans (lead_rate hi hc)⟩
  have hh : Tendsto (fun i => |S i| * T i) l (𝓝 0) := hz.congr'
    (hs.mono fun i hi => by dsimp; rw [abs_of_nonneg hi])
  refine ⟨?_,amplified hh (hn.mono fun _ h' => h'.1),amplified hh (hn.mono fun _ h' => h'.2)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := ht.const_mul 224
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  exact hn.mono fun _ hi => (Real.norm_eq_abs _).trans_le hi.1

end Plume
end Moat
