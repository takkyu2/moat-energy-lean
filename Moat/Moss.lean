module

public import Moat.SprigCharge
public import Moat.JetSmooth

/-! # Site distance and an absolute volume bound for metric balls
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Moss
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Sprig Moat.Chords Moat.Aperture
variable {p q : Site B} {r s : ℝ} {i j N : ℕ}

def reach (p q : Site B) : ℝ := gap p q * B
def ball (p : Site B) (r : ℝ) := univ.filter fun q => reach p q ≤ r

theorem step (h : adjacent x y) : reach x y ≤ 16 := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  rw [reach,←le_div_iff₀ hb]
  rcases h with rfl|rfl|rfl|rfl
  · rw [gap_comm];exact Jet.x_step _
  · simpa only [sub_add_cancel] using Jet.x_step (x-ex B)
  · rw [gap_comm];exact Pane.step_bound B _
  simpa only [sub_add_cancel] using Pane.step_bound B (x-ey B)

theorem change_le (h : adjacent x y) (p : Site B) : |reach y p - reach x p| ≤ 16 := by
  have he := step h
  unfold reach at *
  rw [abs_le]
  have hb := Nat.cast_nonneg (α:=ℝ) B
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right (gap_tri x y p) hb]
  rw [gap_comm x y] at he
  linarith only [he,mul_le_mul_of_nonneg_right (gap_tri y x p) hb]

theorem count (p : Site B) (hr : 1 ≤ r) : ((ball p r).card:ℝ) ≤ 144*r^2 := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hp := zero_lt_one.trans_le hr
  by_cases h : 2*r/B ≤ 1/2
  · have hc : (ball p r).card ≤ (disk B (2*r/B)).card := by
      apply card_le_card_of_injOn (fun k => k-p)
      · intro k hk
        have he := (le_div_iff₀ hb).mpr (show gap p k*B ≤ r from (mem_filter.mp hk).2)
        rw [gap_comm] at he
        exact mem_filter.mpr ⟨mem_univ _,(gap_sub k p).trans (by rw [mul_div_assoc];gcongr)⟩
      intro u _ v _ e
      exact sub_left_inj.mp e
    refine (Nat.cast_le.mpr hc).trans ((disk_card (by positivity) h ?_).trans_eq ?_)
    · rw [div_mul_cancel₀ _ hb.ne']
      linarith
    unfold volume
    field_simp
    ring
  have he := lt_of_not_ge h
  rw [lt_div_iff₀ hb] at he
  refine (Nat.cast_le.mpr (card_le_card (subset_univ (ball p r)))).trans ?_
  simp only [card_univ,card_site,Nat.cast_pow]
  nlinarith only [pow_le_pow_left₀ hb.le (by linarith : (B:ℝ) ≤ 4*r) 2,sq_nonneg r]

end Moss
end Moat
