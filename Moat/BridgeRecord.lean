module

public import Moat.BridgeShell

/-! # A two-scale record for a narrow angular window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Bridge
open Moat.Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}

variable {w D : ℝ}


open Moat.Screen
variable {j : ℕ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}

structure Parameters (L N j : ℕ) (δ d h w r a b : ℝ) : Prop extends Scales L N δ d h where
  lower : d^4 ≤ h
  upper : h ≤ d*r
  grow : h ≤ w
  span : w ≤ r
  endpt : r ≤ d
  points : (N:ℝ) ≤ w*volume L
  stop : 3 ≤ 4^j*h
  margin : 96*d*h ≤ a
  beta : 0 < b
  cheap : b^2*4000000 ≤ 1

omit [NeZero L] in
theorem Parameters.wpos (p : Parameters L N j δ d h w r a b) : 0 < w :=
  p.low.trans_le p.grow

omit [NeZero L] in
theorem Parameters.rpos (p : Parameters L N j δ d h w r a b) : 0 < r :=
  p.wpos.trans_le p.span

omit [NeZero L] in
theorem Parameters.apos (p : Parameters L N j δ d h w r a b) : 0 < a :=
  lt_of_lt_of_le (by have := p.toScales.pos;have := p.low;positivity) p.margin

omit [NeZero L] in
theorem Parameters.large (p : Parameters L N j δ d h w r a b) : 1 ≤ w*L :=
  p.fine.trans (mul_le_mul_of_nonneg_right p.grow (Nat.cast_nonneg _))

omit [NeZero L] in
theorem Parameters.gridR (p : Parameters L N j δ d h w r a b) : 1 ≤ r*L :=
  p.large.trans (mul_le_mul_of_nonneg_right p.span (Nat.cast_nonneg _))

theorem Parameters.bounded (p : Parameters L N j δ d h w r a b) (x : Site L) :
    weight (channel (innerCut L d h) x) ≤ a := by
  refine (channel_weight _ _).trans ((div_le_iff₀ (volume_pos L)).mpr ?_)
  have hs := p.toScales
  linarith only [inner_area hs.pos (by linarith only [hs.small]) hs.low
    (hs.sq.trans hs.lt) hs.fine,mul_le_mul_of_nonneg_right p.margin (volume_pos L).le]

def strip (L : ℕ) [NeZero L] (d h w : ℝ) := innerCut L d w - innerCut L d h

theorem strip_props (L : ℕ) [NeZero L] (d : ℝ) (hhw : h ≤ w) :
    UnitMask (strip L d h w) ∧ (∀ k, strip L d h w k ≠ 0 → k ∈ shell L w) ∧
    (∀ k, strip L d h w k * innerCut L d h k = 0) := by
  have hh (k : Site L) (hk : k ∈ shell L h) : strip L d h w k = 0 := by
    simp [strip,innerCut,cut,hk,shell_mono L hhw hk]
  have ho (k : Site L) (hk : k ∉ shell L h) : innerCut L d h k = 0 := by
    simp [innerCut,cut,hk]
  refine ⟨fun k => ?_,fun k hx => ?_,fun k => ?_⟩
  · by_cases hk : k ∈ shell L h
    · rw [hh k hk];norm_num
    rw [strip,Pi.sub_apply,ho k hk,sub_zero]
    exact inner_unit L d w k
  · by_contra hn
    have he := ho k (fun h => hn (shell_mono L hhw h))
    simp [strip,he,show innerCut L d w k = 0 by simp [innerCut,cut,hn]] at hx
  by_cases hk : k ∈ shell L h
  · rw [hh k hk,zero_mul]
  rw [ho k hk,mul_zero]

def value (Z : Finset (Site L)) (r d h w b : ℝ) (Q : I → Site L → ℝ) (ha : 0 < a) :=
  V Z r b (innerCut L d h) (strip L d h w) Q ha

def read (Z : Finset (Site L)) (r d h w b : ℝ) (Q : I → Site L → ℝ) (ha : 0 < a) :=
  smooth Z r (put (innerCut L d w) (value Z r d h w b Q ha))

theorem read_eq (Z : Finset (Site L)) (r d h w b : ℝ) (Q : I → Site L → ℝ) (ha : 0 < a) :
    Screen.Test Z r b (innerCut L d h) (strip L d h w) Q ha = read Z r d h w b Q ha := by
  rw [test_eq,show innerCut L d h + strip L d h w = innerCut L d w by
    unfold strip;abel]
  rfl

theorem limited (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z)
    (Q : I → Site L → ℝ) : Limited (read Z r d h w b Q p.apos) (testNorm r w a b) := by
  rw [←read_eq]
  have he := strip_props L d p.grow
  exact limit hz p.wpos p.span (by linarith only [p.span,p.endpt,p.small]) p.large
    he.1 he.2.1 p.beta p.apos p.bounded Q

end Bridge
end Moat
