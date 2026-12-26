module

public import Moat.Ruler

/-! # Kernel checked enclosure arithmetic for positive monomials, sums and radicals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L : ℕ} {x y f g r t v : ℝ}
variable {a b c d : Rank} {s : Base L x y}

structure Band (s : Base L x y) (z : ℝ) (a b : Rank) : Prop where
  low : s.value a ≤ z
  high : z ≤ s.value b

namespace Band
theorem pos (p : Band s f a b) : 0 < f := (s.value_pos a).trans_le p.low

theorem le (p : Band s f a b) (q : Band s g c d) (h : b.fits c := by decide) :
    f ≤ g := p.high.trans ((s.mono h).trans q.low)

theorem adapt (p : Band s f a b) (h : c.fits a := by decide) (h' : b.fits d := by decide) :
    Band s f c d :=
  ⟨(s.mono h).trans p.low,p.high.trans (s.mono h')⟩

theorem mul (p : Band s f a b) (q : Band s g c d) :
    Band s (f*g) (a.plus c) (b.plus d) := by
  constructor <;> rw [s.value_plus]
  · exact mul_le_mul p.low q.low (s.value_pos c).le p.pos.le
  exact mul_le_mul p.high q.high q.pos.le (s.value_pos b).le

theorem pow (p : Band s f a b) (n : ℕ) :
    Band s (f^n) (a.mul n) (b.mul n) := by
  constructor <;> rw [s.value_mul]
  · exact pow_le_pow_left₀ (s.value_pos _).le p.low _
  exact pow_le_pow_left₀ p.pos.le p.high _

theorem inv (p : Band s f a b) : Band s f⁻¹ b.inv a.inv := by
  constructor <;> rw [s.value_inv]
  · simpa only [one_div] using one_div_le_one_div_of_le p.pos p.high
  simpa only [one_div] using one_div_le_one_div_of_le (s.value_pos _ ) p.low

theorem div (p : Band s f a b) (q : Band s g c d) :
    Band s (f/g) (a.plus d.inv) (b.plus c.inv) := by
  rw [div_eq_mul_inv]
  exact p.mul q.inv

theorem add (p : Band s f a b) (q : Band s g c d) :
    Band s (f+g) (a.pick c) ((b.join d).plus (.tick 1)) := by
  constructor
  · rw [Rank.pick]
    split
    · exact q.low.trans (le_add_of_nonneg_left p.pos.le)
    exact p.low.trans (le_add_of_nonneg_right q.pos.le)
  rw [s.value_plus,s.value_tick,zpow_one]
  have hb : b.fits (b.join d) := by simp [Rank.fits,Rank.join]
  have hd : d.fits (b.join d) := by simp [Rank.fits,Rank.join]
  exact (add_le_add (p.high.trans (s.mono hb)) (q.high.trans (s.mono hd))).trans
    ((mul_two _).symm.le.trans (mul_le_mul_of_nonneg_left s.two (s.value_pos _).le))

theorem sqrt (p : Band s f a b) : Band s (√f) a.floor b.ceil := by
  have ha : (a.floor.mul 2).fits a := by
    norm_num [Rank.floor,Rank.mul,Rank.fits]
    omega
  have hb : b.fits (b.ceil.mul 2) := by
    norm_num [Rank.ceil,Rank.mul,Rank.fits]
    omega
  have hl := (s.mono ha).trans p.low
  have hh := p.high.trans (s.mono hb)
  rw [s.value_mul] at hl hh
  exact ⟨le_sqrt_of_sq_le hl,(Real.sqrt_le_iff).mpr ⟨(s.value_pos _).le,hh⟩⟩

theorem lt (p : Band s f a b) (q : Band s g c d) (h : (b.plus (.tick 1)).fits c := by decide) :
    f < g := by
  have hl := (s.mono h).trans q.low
  rw [s.value_plus,s.value_tick,zpow_one] at hl
  exact p.high.trans_lt ((lt_mul_of_one_lt_right (s.value_pos b)
    (one_lt_two.trans_le s.two)).trans_le hl)
end Band

end Ruler
end Moat
