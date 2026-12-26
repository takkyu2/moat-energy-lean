module

public import Moat.PaneScene

/-! # The local derivative certificate required by the cell bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Pane
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}


variable {U : Site L → Site L → ℝ}

def error (Z : Finset (Site L)) (f g : Site L → ℝ) (U : Site L → Site L → ℝ)
    (P q i : Site L) := scene Z f g P q i - U P i

omit [NeZero L] in
theorem diff_offset (x y : Ix H) (h : x.2 = true ∨ y.2 = true)
    (k : Site L) (f : Site L → ℝ) (a b : ℝ) :
    Track.diff k x y (fun q => f q/a-b) = Track.diff k x y f/a := by
  rcases x with ⟨m,_|_⟩ <;> rcases y with ⟨n,_|_⟩ <;>
    simp_all only [Track.diff,Track.delta,Bool.false_eq_true,ite_true,ite_false,
      or_self,or_true,true_or] <;> ring

theorem diff_beam (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (hh : Track.Grid L H u) (hu : 0 < u) (hur : u ≤ r)
    (hx : x.2 = true ∨ y.2 = true) (k P i : Site L) :
    |Track.diff k x y (fun q => raw Z f g P q i)| ≤ 2000000*u/r := by
  have h := beam_regular hz hf hg P i
  have he := diff_linear k x y (beam Z f g P i) (fun q => beam Z f g P i (P-q)) 0
  simp only [sub_zero,ite_self] at he
  unfold raw
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (regular_size hh hz.1 hu hur h hx k)
    (regular_size hh hz.1 hu hur (h.flip P) hx k)).trans_eq (by ring))

theorem higher (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (hh : Track.Grid L H u) (hu : 0 < u) (hur : u ≤ r)
    (hx : x.2 = true ∨ y.2 = true) (k P : Site L) :
    ∑ i, Track.diff k x y (fun q => error Z f g U P q i)^2 ≤
      10^21*(u/r)^2 := by
  have he := (Few.diff (fun q => hz.raw_few f g P q) x y k).squares
    (diff_beam hz hf hg hh hu hur hx k P)
  simp only [error,scene,diff_offset x y hx,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [div_le_iff₀ hz.pos]
  refine he.trans ?_
  rw [←div_pow,show 2000000*u/r = 2000000*(u/r) by ring]
  linarith only [show 0 ≤ Z.card * (u/r)^2 by positivity]

theorem squared (f g : Site L → ℝ) :
    ∑ i, (f i+g i)^2 ≤ 2*(∑ i, f i^2) + 2*(∑ i, g i^2) := by
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (f i-g i)]

theorem triangle (f g p : Site L → ℝ) :
    ∑ i, (f i-g i)^2 ≤ 2*(∑ i, (f i-p i)^2) + 2*(∑ i, (p i-g i)^2) := by
  simpa only [sub_add_sub_cancel] using squared (fun i => f i-p i) (fun i => p i-g i)

theorem controlled (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (hh : Track.Grid L H u) (hu : 0 < u) (hur : u ≤ r)
    (he : ∑ i, (error Z f g U P q i)^2 ≤ A) (hk : Offset H k q) :
    Track.Control H (error Z f g U) P k (10^21*(u/r)^2+2*A) := by
  have ha : 0 ≤ A := (sum_nonneg fun i _ => sq_nonneg _).trans he
  intro x y
  by_cases hx : x.2 = true ∨ y.2 = true
  · exact (higher hz hf hg hh hu hur hx k P).trans (le_add_of_nonneg_right (by positivity))
  simp only [not_or,Bool.not_eq_true] at hx
  simp only [diff_const k x y hx.1 hx.2,error]
  have hb := (triangle (scene Z f g P k) (U P) (scene Z f g P q)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (scene_lip hz hf hg P k q) (by norm_num))
      (mul_le_mul_of_nonneg_left he (by norm_num)))
  refine hb.trans (add_le_add ?_ le_rfl)
  rw [gap_comm]
  have ht := pow_le_pow_left₀ (div_nonneg (gap_nonneg q k) hz.1.le)
    (div_le_div_of_nonneg_right (hh.off hk) hz.1.le) 2
  rw [mul_div_assoc] at ht
  linarith only [ht,sq_nonneg (u/r)]

end Pane
end Moat
