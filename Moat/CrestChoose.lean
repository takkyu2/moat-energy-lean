module

public import Moat.CrestLimit

/-! # The four-tip loss is arbitrarily small for all sufficiently dilute states
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
open Moat.Ascent
variable {x z C H δ θ m : ℝ}
theorem tune (C : ℝ) (hm : 0 < m) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 ∧ fixedPart δ C H ≤ m/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_price (a:=25761*C^2) (by positivity : 0 < m/4)] with H hH hp
  have hh := zero_lt_one.trans_le hH
  have h₀ : fixedPart 0 C H < m/2 := by
    simp only [fixedPart,sqrt_zero,mul_zero,zero_mul,zero_add]
    have he : 25761*C^2/H^2 ≤ m/4 := (div_le_iff₀ (by positivity)).mpr
      (hp.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hH (by decide)) (by positivity)))
    linarith
  have ht : Tendsto (fun δ => fixedPart δ C H) (𝓝[>] 0) (𝓝 (fixedPart 0 C H)) :=
    (show Continuous (fun δ => fixedPart δ C H) by
      unfold fixedPart; fun_prop).continuousWithinAt
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨hH,?_⟩
  filter_upwards [ht.eventually_lt_const h₀,hi.eventually_lt_const zero_lt_one,
    eventually_mem_nhdsWithin] with δ hf hd' hd
  exact ⟨hd,hd'.le,hf.le⟩

theorem uniform (hc : 0 < C) (hm : 0 < m) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ depth H x z*L →
      ∀ N (ψ : Wave (Site L)), State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L →
      kinetic ψ ≤ C^2*(x^10/z^2)*volume L →
      (N:ℝ) ≤ occ ψ (edges L (16*(angular δ x z)^2) (depth H x z)) + m*x^4*volume L := by
  filter_upwards [tune C hm] with H hH
  filter_upwards [hH.2] with δ hδ
  exact finite hc hm hH.1 hδ.1 hδ.2.1 hδ.2.2

end Crest
end Moat
