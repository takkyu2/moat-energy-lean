module

public import Moat.RulerBand
public import Moat.Atlas
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Exact enclosures for torus length, small parameter and logarithmic powers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L : ℕ} {x y f g r t v : ℝ}
variable {a b c d : Rank}

def key (l e k : ℤ) : Rank := ⟨l,(size:ℤ)*l-e,(depth:ℤ)*((size:ℤ)*l-e)+k⟩

abbrev Range (s : Base L x y) (f : ℝ) (l e u v : ℤ) :=
  Band s f (key l e u) (key l e v)

abbrev Exact (s : Base L x y) (f : ℝ) (l e u : ℤ) := Range s f l e u u

namespace Base
variable (s : Base L x y)
include s

theorem unit : Exact s 1 0 0 0 :=
  ⟨s.value_zero.le,s.value_zero.ge⟩

theorem box_bound : Exact s (L:ℝ) 1 0 0 :=
  ⟨s.value_box.le,s.value_box.ge⟩

theorem volume_bound : Exact s (volume L) 2 0 0 := s.box_bound.pow 2

theorem axis : Exact s x 0 1 0 :=
  ⟨s.value_rad.le,s.value_rad.ge⟩

theorem power (i : ℤ) : Exact s (y^i) 0 0 i := by
  have he : key 0 0 i = .tick i := by simp [key,Rank.tick]
  have hp : s.value (key 0 0 i) = y^i := by rw [he,s.value_tick]
  exact ⟨hp.le,hp.ge⟩

theorem log_base : Exact s y 0 0 1 := by simpa only [zpow_one] using s.power 1

theorem coeff (f : ℝ) (hl : 1 ≤ f) (hu : f ≤ y) :
    Range s f 0 0 0 1 :=
  ⟨s.unit.low.trans hl,hu.trans s.log_base.high⟩

theorem C (f : ℝ) (hl : 1 ≤ f := by norm_num) (hu : f ≤ 10^200 := by norm_num) :
    Range s f 0 0 0 1 :=
  s.coeff f hl (hu.trans s.large)

theorem pi : Range s Real.pi 0 0 0 1 :=
  s.C _ (by linarith only [pi_gt_three]) (by linarith only [pi_lt_four])

theorem mesh : Range s (Atlas.step L) (-1) 0 0 2 :=
  ((s.C 2).mul s.pi).div s.box_bound

theorem start : 0 < (L:ℝ) := s.box_bound.pos

theorem tiny : x ≤ 1/10^100 := s.axis.le (s.unit.div (s.C (10^100)))
end Base

namespace Band
variable {s : Base L x y}
theorem weaken (p : Band s f a b) (h : f ≤ g) (h' : g ≤ t)
    (q : Band s t c d) : Band s g a d :=
  ⟨p.low.trans h,h'.trans q.high⟩

theorem subst (p : Band s f a b) (h : g = f) : Band s g a b := h.symm ▸ p

theorem bound (p : Band s f a b) (q : Band s g c d) (k : ℤ)
    (h : (b.plus (.tick k)).fits c := by decide) :
    f*y^k ≤ g := by
  have hh := (s.mono h).trans q.low
  rw [s.value_plus,s.value_tick] at hh
  exact (mul_le_mul_of_nonneg_right p.high (by have := s.pos; positivity)).trans hh

end Band

end Ruler
end Moat
