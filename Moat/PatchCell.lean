module

public import Moat.PatchSparse
public import Moat.JetCell

/-! # Local coefficient control for the central replacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}

def error (α C : ℝ) (F : Site L → Site L → J → ℝ) (p q : Site L) (i : J) :=
  F (p-q) q i - lift α C F p i

omit [NeZero L] in
theorem divide (c : Site L) (x y : Ix H) (u : Site L → ℝ) (b : ℝ) :
    Track.diff c x y (fun q => u q / b) = Track.diff c x y u / b := by
  rcases x with ⟨m,_|_⟩ <;> rcases y with ⟨n,_|_⟩ <;>
    simp only [Track.diff,Track.delta,Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem normalized {u : Site L → ℝ} (hd : 0 < d) (hC : 0 < C)
    (h : Jet.Smooth d C (fun _ => True) u) :
    Pane.Regular d (fun k => u k / C) := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨fun k => ?_,fun k => ?_,fun k => ?_⟩
  · rw [←sub_div,abs_div,abs_of_pos hC]
    refine (div_le_div_of_nonneg_right (h.first hd trivial trivial (Jet.x_step k)) hC.le).trans ?_
    field_simp
    norm_num
  · rw [←sub_div,abs_div,abs_of_pos hC]
    refine (div_le_div_of_nonneg_right (h.first hd trivial trivial (Pane.step_bound L k)) hC.le).trans ?_
    field_simp
    norm_num
  rw [←sub_div,←sub_div,←sub_div,abs_div,abs_of_pos hC]
  refine (div_le_div_of_nonneg_right (h.cross k ⟨trivial,trivial,trivial,trivial⟩) hC.le).trans ?_
  field_simp
  norm_num

theorem component {c : Site L} (h : Data α η A C d F) (hC : 0 < C)
    (hh : Track.Grid L H t) (ht : 0 < t) (hd : t ≤ d)
    (hr : radius (p-q) q ≤ 4*t) (hc : Offset H c q)
    (hf : Jet.Smooth d (C*d) (fun _ => True) (fun q => F (p-q) q i))
    (x y : Ix H) :
    |Track.diff c x y (fun v => error α C F p v i)| ≤ 10^6*(C*Fringe.factor α)*t := by
  have h₀ := ht.trans_le hd
  have h₁ := le_mul_of_one_le_right hC.le (factor_min α)
  by_cases hx : x.2 = true ∨ y.2 = true
  · have he := Pane.regular_size hh h₀ ht hd (normalized h₀ (by positivity) hf) hx c
    rw [divide,abs_div,abs_of_pos (mul_pos hC h₀),div_le_iff₀ (mul_pos hC h₀)] at he
    have he' := Pane.diff_offset x y hx c (fun q => F (p-q) q i) 1 (lift α C F p i)
    simp only [div_one] at he'
    unfold error
    rw [he']
    refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 10^6)) ht.le))
    field_simp
    ring
  simp only [not_or,Bool.not_eq_true] at hx
  rw [Pane.diff_const c x y hx.1 hx.2,error]
  have he := (h.compatible i).error h.price (p-c) c
  rw [sub_add_cancel] at he
  have hr' : radius (p-c) c ≤ 324*t := by
    have hb := Aperture.back_gap p (p-c) q
    rw [sub_sub_cancel] at hb
    rw [radius] at hr ⊢
    linarith only [hr,hh.off hc,gap_comm q c,hb,change_g (p-c) (p-q),change_g c q,ht]
  exact he.trans ((mul_le_mul_of_nonneg_left hr' (mul_nonneg (by norm_num) h.price)).trans
    (by linarith only [mul_nonneg h.price ht.le]))

theorem control {c : Site L} (h : Data α η A C d F) (hC : 0 < C)
    (hs : ∀ k l, Sparse B (F k l))
    (hh : Track.Grid L H t) (ht : 0 < t) (hd : t ≤ d)
    (hr : radius (p-q) q ≤ 4*t) (hc : Offset H c q)
    (hf : ∀ i, Jet.Smooth d (C*d) (fun _ => True) (fun q => F (p-q) q i)) :
    Track.Control H (error α C F) p c (10^12*weight α C B*t^2) := by
  intro x y
  have hh' (q : Site L) : Sparse (B+B) (error α C F p q) :=
    (hs (p-q) q).sub (h.sparse hs p)
  exact ((Sparse.diff hh' x y c).squares
    (fun i => component h hC hh ht hd hr hc (hf i) x y)).trans_eq (by rw [weight];ring)

end Patchwork
end Moat
