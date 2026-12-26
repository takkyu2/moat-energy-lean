module

public import Moat.SlantLow

/-! # A common angular region for two neighboring panels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

structure Scales (σ d p b : ℝ) : Prop where
  hσ : σ^2 = 1
  hd : 0 < d
  hp : 0 < p
  hp' : p ≤ 1/10000
  hdp : d ≤ p^2
  hb : 0 < b
  small : 10^10*b ≤ d^2

namespace Scales

theorem dp (f : Scales σ d p b) : d ≤ p :=
  f.hdp.trans (pow_le_of_le_one f.hp.le (by linarith [f.hp']) (by decide))

theorem hd' (f : Scales σ d p b) : d ≤ 1/1000 := by linarith [f.dp,f.hp']

theorem bd (f : Scales σ d p b) : 10^10*b ≤ d :=
  f.small.trans (pow_le_of_le_one f.hd.le (by linarith [f.hd']) (by decide))

theorem bp (f : Scales σ d p b) : b ≤ p := by linarith [f.bd,f.dp,f.hb]

theorem limit (f : Scales σ d p b) : b ≤ 1/100 := by linarith [f.bp,f.hp']

end Scales

def region (L : ℕ) [NeZero L] (σ p b w : ℝ) :=
  (shell L b).filter fun k => 1/2 ≤ σ*s k.1 ∧ 1/4 ≤ c k.2 ∧ |s k.2-w| ≤ 20*p

theorem situated (f : Scales σ d p b) (hw : |w| ≤ 9/10+p)
    (hk : Thin b k) (hs : 0 < σ*s k.1) (hx : |s k.2-w| ≤ 20*p) :
    k ∈ region L σ p b w := by
  have hh : |s k.2| ≤ 19/20 := by linarith [abs_sub_abs_le_abs_sub (s k.2) w,f.hp']
  have hc := Prism.safe f.limit hk hh
  have hy : |c k.1| ≤ 4/5 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hk.equation,(abs_le.mp (c_range k.2)).2,f.limit]
  have hz := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hz
  have he : (σ*s k.1)^2+c k.1^2 = 1 := by rw [mul_pow,f.hσ,one_mul,cs]
  exact mem_filter.mpr ⟨mem_shell.mpr hk,by nlinarith only [hz,he,hs],by linarith,hx⟩

omit [NeZero L] in
theorem source (f : Scales σ d p b) (hu : |u-w| ≤ 2*p) (hv : |v-w| ≤ 2*p)
    (he : pattern σ d u v k l ≠ 0) :
    0 < σ*s k.1 ∧ |s k.2-w| ≤ 4*p ∧ |s l.2-w| ≤ 4*p := by
  have ha {z : ℝ} (hz : |z-w| ≤ 2*p) (q : Site L) (hq : panel σ d z q ≠ 0) :
      0 < σ*s q.1 ∧ |s q.2-w| ≤ 4*p :=
    ⟨(panel_active f.hd hq).1,(abs_sub_le _ z _).trans
      (by linarith only [hz,(panel_active f.hd hq).2,f.dp])⟩
  rcases linked f.hd he with ⟨hk,hl⟩|⟨hl,hk⟩
  · exact ⟨(ha hu k hk).1,(ha hu k hk).2,(ha hv l hl).2⟩
  exact ⟨(ha hv k hk).1,(ha hv k hk).2,(ha hu l hl).2⟩

end Facet
end Moat
