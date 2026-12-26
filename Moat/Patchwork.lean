module

public import Moat.ChordExtension
public import Moat.FringeFit
public import Moat.ShearRows

/-! # Extension of a symmetric vector with a common witness for both legs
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

/-- A transverse tip and a remote point, in either order. -/
def Faces (α η A : ℝ) (F : Site L → Site L → J → ℝ) (k l : Site L) :=
  ∃ o u w, ((u = k ∧ w = l) ∨ (u = l ∧ w = k)) ∧
    jac o u ≤ α/4 ∧ jac o u ≤ η ∧ |Chords.c (turn o u).1| ≤ η ∧
    α ≤ jac o w ∧ ∑ i, F k l i ^ 2 ≤ A * π * jac o w

/-- Local conditions on the two-leg data, before passing to the total momentum.
The derivative bound is per component, before taking any sum over the labels. -/
structure Data (α η A C d : ℝ) (F : Site L → Site L → J → ℝ) : Prop where
  transverse : 0 < α
  slope : 0 ≤ C
  limits : ∀ k l i, 0 ≤ F k l i ∧ F k l i ≤ C*d
  flip : ∀ k l, F k l = F l k
  move : ∀ k l v q i, |F k l i - F v q i| ≤ C*(gap k v + gap l q)
  live : ∀ k l, F k l ≠ 0 → Faces α η A F k l

def lift (α C : ℝ) (F : Site L → Site L → J → ℝ) (p : Site L) (i : J) :=
  extend (C * Fringe.factor α) (fun k l => F k l i) p

variable (h : Data α η A C d F)
include h

omit [NeZero L] in
theorem Data.price : 0 ≤ C * Fringe.factor α :=
  mul_nonneg h.slope (zero_le_one.trans (factor_min α))

theorem Data.local_bound (hk : F k l ≠ 0) (hv : height v ≤ t) (hq : height q ≤ t)
    (h₁ : height k ≤ t) (h₂ : height l ≤ t) (hg : gap (k+l) (v+q) ≤ 4*t) (i : J) :
    |F k l i - F v q i| ≤ C * Fringe.factor α * t := by
  obtain ⟨o,u,w,hw,ha,_,_,hb,_⟩ := h.live k l hk
  have hx : F k l = F u w ∧ height u ≤ t ∧ height w ≤ t ∧ u+w = k+l := by
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,h₁,h₂,rfl⟩
    exact ⟨h.flip ..,h₂,h₁,add_comm ..⟩
  rw [hx.1, mul_assoc]
  rw [← hx.2.2.2] at hg
  rcases match_pair h.transverse ((height_nonneg _).trans hv) ha hb
    hx.2.1 hx.2.2.1 hv hq hg with hs|hs
  · exact (h.move ..).trans (mul_le_mul_of_nonneg_left hs h.slope)
  rw [h.flip v q]
  exact (h.move ..).trans (mul_le_mul_of_nonneg_left hs h.slope)

theorem Data.compatible (i : J) :
    Compatible (C * Fringe.factor α) (fun k l => F k l i) := by
  refine ⟨fun k l => (h.limits k l i).1,fun k l v q => ?_⟩
  let t := radius k l + radius v q + gap (k+l) (v+q)
  have ha : radius k l ≤ t := by
    unfold t
    linarith only [radius_nonneg v q,gap_nonneg (k+l) (v+q)]
  have hb : radius v q ≤ t := by
    unfold t
    linarith only [radius_nonneg k l,gap_nonneg (k+l) (v+q)]
  have hg : gap (k+l) (v+q) ≤ 4*t := by
    unfold t
    linarith only [radius_nonneg k l, radius_nonneg v q, gap_nonneg (k+l) (v+q)]
  have hk : height k ≤ t := (le_add_of_nonneg_right (height_nonneg l)).trans ha
  have hl : height l ≤ t := (le_add_of_nonneg_left (height_nonneg k)).trans ha
  have hv : height v ≤ t := (le_add_of_nonneg_right (height_nonneg q)).trans hb
  have hq : height q ≤ t := (le_add_of_nonneg_left (height_nonneg v)).trans hb
  by_cases hx : F k l = 0
  · by_cases hy : F v q = 0
    · simp only [hx,hy,Pi.zero_apply,sub_self,abs_zero]
      exact mul_nonneg h.price ((radius_nonneg ..).trans ha)
    rw [abs_sub_comm]
    exact h.local_bound hy hk hl hv hq (by rwa [gap_comm]) i
  exact h.local_bound hx hv hq hk hl hg i

theorem Data.support (p : Site L) (i : J) :
    0 ≤ lift α C F p i ∧ lift α C F p i ≤ F (best p).1 (best p).2 i :=
  (h.compatible i).support h.price p

theorem Data.squares (p : Site L) :
    ∑ i, lift α C F p i ^ 2 ≤ ∑ i, F (best p).1 (best p).2 i ^ 2 :=
  sum_le_sum fun i _ => pow_le_pow_left₀ (h.support p i).1 (h.support p i).2 _

theorem Data.witness (hp : lift α C F p ≠ 0) :
    F (best p).1 (best p).2 ≠ 0 ∧ distanceTo p (best p) ≤ d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have hi' : 0 < lift α C F p i := (h.support p i).1.lt_of_ne (Ne.symm hi)
  refine ⟨fun hf => (hi'.trans_le (h.support p i).2).ne' (congrFun hf i),?_⟩
  let w := Chords.witness (C*Fringe.factor α) (fun k l => F k l i) p
  have he : 0 < Chords.value (C*Fringe.factor α) (fun k l => F k l i) p w :=
    (lt_max_iff.mp hi').resolve_right (lt_irrefl _)
  have hs : C ≤ C*Fringe.factor α := le_mul_of_one_le_right h.slope (factor_min α)
  have hh (z : Two L) : 0 ≤ distanceTo p z := add_nonneg (radius_nonneg ..) (gap_nonneg ..)
  have hx := (mul_le_mul hs (le_add_of_nonneg_left (hh w)) (hh (best p)) h.price).trans_lt
    ((sub_pos.mp he).trans_le (h.limits w.1 w.2 i).2)
  exact (lt_of_mul_lt_mul_left hx h.slope).le

theorem Data.position (hp : lift α C F p ≠ 0) :
    Origin α d p ∧ ∃ o u w, height u ≤ d ∧ height w ≤ d ∧ gap p (u+w) ≤ d ∧
      jac o u ≤ η ∧ |Chords.c (turn o u).1| ≤ η ∧ α ≤ jac o w ∧
      ∑ i, lift α C F p i ^ 2 ≤ A * π * jac o w := by
  obtain ⟨hf,hp'⟩ := h.witness hp
  obtain ⟨o,u,w,hw,ha,ha',hc,hb,hs⟩ := h.live _ _ hf
  have ht : radius u w + gap p (u+w) ≤ d := by
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hp'
    rw [radius,add_comm (height _),add_comm (best p).2]
    exact hp'
  have hu := (le_add_of_nonneg_right (height_nonneg w)).trans
    ((le_add_of_nonneg_right (gap_nonneg p (u+w))).trans ht)
  have hv := (le_add_of_nonneg_left (height_nonneg u)).trans
    ((le_add_of_nonneg_right (gap_nonneg p (u+w))).trans ht)
  have hg := (le_add_of_nonneg_left (radius_nonneg u w)).trans ht
  exact ⟨⟨o,u,w,ha,hb,hu,hv,hg⟩,o,u,w,hu,hv,hg,ha',hc,hb,(h.squares p).trans hs⟩

theorem Data.located {δ : ℝ} (hd : d ≤ η*δ) : Located α η δ A (lift α C F) := by
  intro p hp
  obtain ⟨o,u,w,hu,hw,hg,ha,hc,hb,hs⟩ := (h.position hp).2
  exact ⟨o,u,w,⟨hu.trans hd,hw.trans hd,hg.trans hd,ha,hc,hb⟩,hs⟩

theorem Data.bound (ha : 0 ≤ A) (p : Site L) :
    ∑ i, lift α C F p i ^ 2 ≤ A * π := by
  by_cases hp : lift α C F p = 0
  · simp only [hp,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    positivity
  obtain ⟨_,_,_,_,_,_,_,_,_,hs⟩ := (h.position hp).2
  exact hs.trans (mul_le_of_le_one_right (by positivity) (s_range _))

end Patchwork
end Moat
