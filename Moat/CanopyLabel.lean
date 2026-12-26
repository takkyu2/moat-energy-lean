module

public import Moat.Canopy

/-! # Moving the amplitude onto the localization index
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


def drift (Z : Finset (Site L)) (g m : Site L → ℝ) (i k : Site L) :=
  Screen.front Z g i k * (m k-m i)

theorem live (hz : Frame r Z) (hk : drift Z g m i k ≠ 0) : gap k i ≤ 15*r := by
  have he : Pane.kernel Z (k-i) ≠ 0 := by
    intro he
    unfold Pane.kernel at he
    exact hk (by simp [drift,Screen.front,he])
  linarith only [hz.live he,hz.1]

theorem drift_sq (hz : Frame r Z) (hτ : 0 < τ) (hg : UnitMask g) (hm : Tame τ m)
    (k : Site L) : ∑ i, drift Z g m i k ^ 2 ≤ (150*r/τ)^2 := by
  have hu := Screen.front_sq hz.2.2.1 g k
  refine (sum_le_sum (g:=fun i => (Screen.front Z g i k)^2*(150*r/τ)^2) ?_).trans ?_
  · intro i _
    by_cases hn : drift Z g m i k = 0
    · rw [hn,zero_pow (by decide : 2 ≠ 0)]
      positivity
    rw [drift,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hm.2.2 _ _).trans
      (div_le_div_of_nonneg_right (by linarith only [live hz hn]) hτ.le)) 2
  rw [←sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hu.trans ((pow_le_pow_left₀
    (hg k).1 (hg k).2 2).trans_eq (one_pow _)))

theorem delta (M : Family L Unit (Site L)) (ψ : Wave (Site L))
    (Z : Finset (Site L)) (f : Site L → ℝ) (he : ∀ k ∈ shell L t, m k ≠ 0 → g k = 1) :
    test M ψ Z f m t t - test (weightBy M m) ψ Z f g t t =
      line M ψ (cut (shell L t) f) (fun i => cut (shell L t) (drift Z g m i)) := by
  rw [Ladder.test,Ladder.test,weight_line,←line_sub]
  congr 1
  funext i k
  by_cases hk : k ∈ shell L t
  · simp only [cut,hk,↓reduceIte,drift,Screen.front]
    by_cases hx : m k = 0
    · rw [hx]
      ring
    rw [he k hk hx]
    ring
  simp [cut,hk]

def loss (L N : ℕ) (r t τ : ℝ) := 1000*(150*r/τ)*Relay.rankFee L r t N*√N

theorem label (hψ : State .hard N ψ) (hM : Free M) (hz : Frame r Z)
    (hτ : 0 < τ) (hg : UnitMask g) (hm : Tame τ m) (hf : UnitMask f)
    (hl : Ribbon.Layer L r t) (he : ∀ k ∈ shell L t, m k ≠ 0 → g k = 1) :
    |test M ψ Z f m t t - test (weightBy M m) ψ Z f g t t| ≤ loss L N r t τ := by
  have ha : 0 ≤ 150*r/τ := by have := hz.1; positivity
  rw [delta M ψ Z f he]
  refine (Relay.second hψ.unit hM hf (fun _ _ => live hz) (Subset.refl (shell L t))
    hl.pos hl.le hl.small hl.mesh ha (drift_sq hz hτ hg hm)).trans ?_
  have hu := sqrt_le_sqrt (occ_le hψ (shell L t))
  unfold loss Relay.rankFee
  gcongr

theorem orthogonal (ht : t ≤ 1/4) (hτ : 0 < τ) (hs : τ ≤ 1/32)
    (k : Site L) (hk : k ∈ shell L t) (hb : Fan.band τ k ≠ 0) :
    (Fan.band (1/4) ∘ turn L) k = 1 := by
  have hu := (band_active hτ hb).2
  have he := EdgeMask.axial_cos (q:=k) (η:=1/2) (d:=t) (mem_shell.mp hk)
    (by linarith) (by linarith) le_rfl
  have hx : 2*(1/4:ℝ) ≤ |Chords.s (turn L k).2| := by
    change _ ≤ |Chords.s k.1|
    apply le_of_sq_le_sq _ (abs_nonneg _)
    have hc := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hc ⊢
    linarith only [hc,cs k.1]
  rw [Function.comp_apply,Fan.band,near,near,shade_core (by norm_num)
    ((s_range _).trans (by norm_num)),shade_off (by norm_num) hx,sub_zero]

end Canopy
end Moat
