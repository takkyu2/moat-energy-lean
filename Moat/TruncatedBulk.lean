module

public import Moat.TruncatedChoice
public import Moat.Repulsion
public import Moat.AscentTrial

/-! # Tight hard-core witnesses for thermodynamic lower bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Truncated
open Crush
variable {L N M : ℕ} [NeZero L] {ψ : Wave (Site L)} {u : Repulsion}
    {a b t x y d n μ : ℝ}


open Contour

theorem movement (hμ : 0 < μ) (d : ℝ) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), d*diluteScale n ≤ μ*n := by
  refine Ascent.transfer ?_
  filter_upwards [Ascent.eventually_price (a:=d) hμ] with z hz
  intro x s
  have hx := s.pos
  have hz' := s.zpos
  rw [s.price,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ μ*z*x^10 := mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ μ*z*x^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le s.tiny (by decide)) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ s.one (by decide : 1 ≤ 2)) (by positivity : 0 ≤ μ*x^4)]

theorem tight (h : State u N ψ) (hn : n ≤ density L N)
    (hm : t ≤ lossPrice u * (n-x)) (he : form u ψ ≤ t * volume L) :
    ∃ M ≤ N, ∃ φ : Wave (Site L), State .hard M φ ∧
      x ≤ density L M ∧ density L M ≤ density L N ∧
      cost (parameter u) φ ≤ form u ψ ∧ kinetic φ ≤ (1+9*parameter u) * (t * volume L) := by
  obtain ⟨M,hM,φ,hφ,hf⟩ := hard_witness h
  have hl : (M:ℝ) ≤ N := by exact_mod_cast hM
  have hp := lossPrice_pos u
  have hv := volume_pos L
  have ha := parameter_nonneg u
  have hc := (le_add_of_nonneg_right (mul_nonneg hp.le (sub_nonneg.mpr hl))).trans hf
  refine ⟨M,hM,φ,hφ,?_,div_le_div_of_nonneg_right hl hv.le,hc,
    (above ha φ).trans (mul_le_mul_of_nonneg_left (hc.trans he) (by positivity))⟩
  rw [density,le_div_iff₀ hv] at hn ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hn hp.le,mul_le_mul_of_nonneg_right hm hv.le,
    hf.trans he,positive ha φ]

theorem lower {η t : ℝ} (hn : 0 < n) (hn' : n < 1) (hη : 0 < η)
    (hμ : t ≤ lossPrice u * (η*n))
    (h : ∀ᶠ L in atTop, ∀ [NeZero L] {M} {φ : Wave (Site L)}, State .hard M φ →
      (1-η)*n ≤ density L M → density L M ≤ (1+η)*n →
      kinetic φ ≤ (1+9*parameter u)*(t * volume L) → t * volume L ≤ cost (parameter u) φ) :
    t ≤ reduced u n := by
  refine ge_of_tendsto (reduced_bulk u hn hn' id _ tendsto_id (above_limit hn)) ?_
  filter_upwards [eventually_gt_atTop 0,(above_limit hn).eventually_lt_const hn',
    (above_limit hn).eventually_lt_const (show n < (1+η)*n by nlinarith),h] with L hL hN hd hw
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨ψ,hs,hg⟩ := exists_ground u L (Crush.above n L) (fun _ => particles_le hN.le)
  change t ≤ box u L _
  rw [box_val,hg,le_div_iff₀ (volume_pos L)]
  by_contra! ht
  obtain ⟨M,_,φ,hφ,h₁,h₂,h₃,h₄⟩ := tight (x:=(1-η)*n) hs (above_lt n L).le
    (by rwa [show n-(1-η)*n=η*n by ring]) ht.le
  exact ht.not_ge ((hw hφ h₁ (h₂.trans hd.le) h₄).trans h₃)

end Truncated
end Moat
