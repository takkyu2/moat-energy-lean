module

public import Moat.DahliaLive

/-! # A remote leg forces a quadratic penalty for large displacements
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

def price (α : ℝ) := 32*Fringe.factor α/α

theorem price_pos (hα : 0 < α) : 0 < price α :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (Fringe.factor_min _))) hα

theorem bend (hα : 0 < α) (ht : 0 ≤ t)
    (h₁ : jac o (l+z) ≤ α/4) (h₂ : ∀ i, α ≤ jac i u)
    (h₃ : ∃ i, jac i l ≤ α/4)
    (hk : height (l+z) ≤ t) (hl : height l ≤ t)
    (hu : height u ≤ t) (hv : height v ≤ t)
    (hz : gap z (u+v) ≤ t) :
    gap z 0 ≤ price α*t := by
  have ha (i : Bool) : α ≤ jac i (-u) := by rw [Sill.jac_neg];exact h₂ i
  have he : gap (l+z+ -u) (l+v) ≤ 4*t := by
    have hi := gap_shift z (u+v) (l+ -u)
    rw [show z+(l+ -u) = l+z+ -u by abel,show u+v+(l+ -u)=l+v by abel] at hi
    linarith only [hi,hz,ht]
  have hh := Fringe.match_pair hα ht h₁ (ha o) hk
    (by rw [Offset.height_neg];exact hu) hl hv he
  have hb : α ≤ 1 := (h₂ o).trans (s_range _)
  rw [price,div_mul_eq_mul_div,le_div_iff₀ hα]
  rcases hh with hh|hh
  · have h := gap_shift (l+z) l (-l)
    rw [show l+z+ -l=z by abel,add_neg_cancel] at h
    have hi := mul_le_of_le_one_right (gap_nonneg z 0) hb
    linarith only [hi,h,hh,gap_nonneg (-u) v,gap_nonneg z 0]
  obtain ⟨i,hi⟩ := h₃
  have hg := (perturb i l (-u)).1
  have hf := mul_le_mul_of_nonneg_right (Fringe.diameter z 0) hα.le
  linarith only [hf,hg,hh,hi,ha i,hα,gap_nonneg (l+z) v]

theorem forced (hb : 0 < b) (hθ : 0 < θ) (hα : 0 < α)
    (he : 0 ≤ e) (ht : 10*e ≤ θ) (hd : d ≤ e^2)
    (hh : d ≤ b) (h₀ : 2*θ ≤ α/4) (h₁ : θ^2 ≤ b)
    (h₂ : ∀ i, α ≤ jac i u) (h₃ : height u ≤ b) (h₄ : gap z (u+v) ≤ b)
    (hz : live (edges L (16*e^2) d) b θ o z) :
    gap z 0 ≤ price α*(10*b + height v) := by
  obtain ⟨l,hl,hm⟩ := hz
  obtain ⟨i,hi⟩ := low_jac he hd hl
  obtain ⟨_,hj,_,hk⟩ := active hb hθ hm
  have hl' : height l ≤ d := mem_shell.mp (edges_subset _ _ _ hl)
  have hv := height_nonneg v
  exact bend hα (by positivity) (hj.trans h₀) h₂ ⟨i,by linarith only [hi,ht,h₀,hθ]⟩
    (by linarith only [hk,h₁,hv]) (by linarith only [hl',hh,hb,hv])
    (by linarith only [h₃,hb,hv]) (by linarith only [hb]) (by linarith only [h₄,hb,hv])

end Dahlia
end Moat
