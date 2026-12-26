module

public import Moat.MosaicMotion

/-! # A small periodic block inequality for the canonical thermodynamic energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mosaic
open Moat.Bath
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L B K : ℕ} [NeZero L] [NeZero B]
    {u v : Wave X} {i j : I} {x y : X} {a b c t n : ℝ}

open Moat.Graft
variable {s r : Quad → I} {c d : Quad → ℝ} {z : ℂ} {ε : ℝ}

namespace Ramp
variable {R : ℕ} {p : ZMod B}

variable {ψ : Wave (Site B)} {m : Site B → ℂ}
    {A D P G H k v : ℝ}

theorem expand_boxes {a b c : ℝ}
    (h : ∀ (L : ℕ) [NeZero L], B ∣ L → volume L * a ≤ volume L * b + 100*(volume L*c)/L) :
    a ≤ b := by
  by_contra! he
  obtain ⟨j,hj⟩ := exists_nat_gt (100*c/(a-b))
  let L := (j+1)*B
  have hB : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hL : 0 < L := Nat.mul_pos (by omega) hB
  have : NeZero L := ⟨hL.ne'⟩
  have hx : (j:ℝ) < L := by
    exact_mod_cast (show j < L from lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hB))
  have hy := (div_lt_iff₀ (sub_pos.mpr he)).mp (hj.trans hx)
  have hz := h L (dvd_mul_left B (j+1))
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hk := (le_div_iff₀ hl).mp (sub_le_iff_le_add'.mpr hz)
  linarith only [mul_lt_mul_of_pos_left hy (volume_pos L), hk]

theorem trial_hard (hr : 0 < R) (hb : 2*R ≤ B) (hu : ‖ψ‖ = 1)
    (hm : ∀ p, stencil m p = 0) (ht : ∀ p, ‖m p‖ = t)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (hd : ∀ p, ‖coincide (m p) p ψ‖ ≤ D)
    (hg : ∀ p, ‖ga p ψ‖ ≤ G) (hh : ∀ p, ‖ga2 p ψ‖ ≤ H)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*A ≤ t)
    (hmass : n + pairError R B t A D ≤ (t-4*A)^2) (hv : 0 < v) :
    reduced .hard n ≤ speed R B A G + bend R A H/v + (9+v)*pairError R B t A D := by
  refine expand_boxes (B := B) (c := (t+4*A)^2) fun L _ h => ?_
  have he := double_le hr h hu ht ha hd
  obtain ⟨hl,hx⟩ := mass_range R h hu ht ha hs
  have hm' : n * volume L + double (observed R h m) (joint L ψ) ≤
      total (observed R h m) (joint L ψ) := by
    rw [mul_comm n]
    refine (add_le_add le_rfl he).trans ?_
    rw [←mul_add]
    exact (mul_le_mul_of_nonneg_left hmass (volume_pos L).le).trans hl
  refine (Bath.trial_hard hn hn' (Windows.orthogonal (valid hr hb h)) (normalized L hu)
    hm' hv).trans ?_
  rw [mul_add (volume L),mul_add (volume L),←mul_div_assoc,mul_left_comm (volume L) (9+v)]
  exact add_le_add (add_le_add (add_le_add (motion_le hr hb h hu hm ha hg)
    (div_le_div_of_nonneg_right (curvature_le hr hb h hu hm ha hh) hv.le))
    (mul_le_mul_of_nonneg_left he (by positivity)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity))

theorem trial (u : Repulsion) (hr : 0 < R) (hb : 2*R ≤ B) (hu : ‖ψ‖ = 1)
    (hm : ∀ p, stencil m p = 0) (ht : ∀ p, ‖m p‖ = t)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (hd : ∀ p, ‖coincide (m p) p ψ‖ ≤ D)
    (hg : ∀ p, ‖ga p ψ‖ ≤ G)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*A ≤ t)
    (hmass : n + pairError R B t A D ≤ (t-4*A)^2) (hv : 0 < v) :
    reduced u n ≤ (1+9/v)*speed R B A G + (9+v)*pairError R B t A D := by
  refine expand_boxes (B := B) (c := (t+4*A)^2) fun L _ h => ?_
  have he := double_le hr h hu ht ha hd
  obtain ⟨hl,hx⟩ := mass_range R h hu ht ha hs
  have hm' : n * volume L + double (observed R h m) (joint L ψ) ≤
      total (observed R h m) (joint L ψ) := by
    rw [mul_comm n]
    refine (add_le_add le_rfl he).trans ?_
    rw [←mul_add]
    exact (mul_le_mul_of_nonneg_left hmass (volume_pos L).le).trans hl
  refine (Bath.trial u hn hn' (Windows.orthogonal (valid hr hb h)) (normalized L hu)
    hm' hv).trans ?_
  rw [mul_add (volume L),mul_left_comm (volume L) (1+9/v),mul_left_comm (volume L) (9+v)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (motion_le hr hb h hu hm ha hg)
    (by positivity)) (mul_le_mul_of_nonneg_left he (by positivity)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity))

theorem trial_finite {U : ℝ} (hU : 0 < U) (hr : 0 < R) (hb : 2*R ≤ B) (hu : ‖ψ‖ = 1)
    (hm : ∀ p, stencil m p = 0) (ht : ∀ p, ‖m p‖ = t)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (hd : ∀ p, ‖coincide (m p) p ψ‖ ≤ D)
    (hg : ∀ p, ‖ga p ψ‖ ≤ G)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*A ≤ t)
    (hmass : n ≤ (t-4*A)^2) :
    reduced (.finite U hU) n ≤ speed R B A G + U/2*pairError R B t A D := by
  refine expand_boxes (B := B) (c := (t+4*A)^2) fun L _ h => ?_
  have he := double_le hr h hu ht ha hd
  obtain ⟨hl,hx⟩ := mass_range R h hu ht ha hs
  have hm' : n * volume L ≤ total (observed R h m) (joint L ψ) := by
    rw [mul_comm n]
    exact (mul_le_mul_of_nonneg_left hmass (volume_pos L).le).trans hl
  refine (Bath.trial_finite hU hn hn' (Windows.orthogonal (valid hr hb h)) (normalized L hu)
    hm').trans ?_
  rw [mul_add (volume L),mul_left_comm (volume L) (U/2)]
  exact add_le_add (add_le_add (motion_le hr hb h hu hm ha hg)
    (mul_le_mul_of_nonneg_left he (by positivity)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity))

end Ramp
end Mosaic
end Moat
