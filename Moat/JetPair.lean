module

public import Moat.JetWindow

/-! # Order-independent transverse reconstruction on the central shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


def Faces (d τ t : ℝ) (k q : Site L) := Chart d τ t k q ∨ Chart d τ t q k

theorem Window.chart (hw : Window r d τ Z f m) (hk : Thin (2*t) k)
    (hq : Thin (2*t) q) (hf : f k ≠ 0) (hm : m q ≠ 0) :
    Chart d τ t k q := by
  have he := hw.axis _ hf
  have hh := hw.other _ hm
  exact ⟨hk,hq,by linarith only [he,abs_nonneg (s k.2)],
    by linarith only [hh.1,hw.toSector.pos],by linarith only [hh.2,hw.toSector.pos]⟩

theorem Window.active (hw : Window r d τ Z f m) (hk : Thin (2*t) k) (hq : Thin (2*t) q)
    (he : patched Z f m k q i ≠ 0) : Faces d τ t k q := by
  by_contra hn
  have h₁ : f k*m q = 0 := by
    by_contra h₀
    exact hn (Or.inl (hw.chart hk hq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)))
  have h₂ : f q*m k = 0 := by
    by_contra h₀
    exact hn (Or.inr (hw.chart hq hk (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)))
  exact he (by simp [patched,unfold_datum,term,h₁,h₂])

variable {k' q' : Site L}

theorem Window.trace (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hk : Thin (2*t) k) (hq : Thin (2*t) q) (hf : f k' ≠ 0) (hm : m q' ≠ 0)
    (he : gap k' k + gap q' q ≤ d) :
    Chart d τ t k q := by
  have hx := abs_le.mp ((abs_abs_sub_abs_le ..).trans (sine_gap k' k))
  have hy := abs_le.mp ((abs_abs_sub_abs_le ..).trans (sine_gap q' q))
  have h₁ := hw.axis _ hf
  have h₂ := hw.other _ hm
  have hd : d ≤ τ/4 := by
    linarith only [hs.side,mul_le_mul_of_nonneg_right hs.small hs.tau.le,hs.tau]
  refine ⟨hk,hq,?_,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2,he,h₁,h₂.1,h₂.2,
    hd,gap_nonneg k' k,gap_nonneg q' q,hs.dpos]

theorem Window.from_close (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hk : Thin (2*t) k) (hq : Thin (2*t) q)
    (hf : f k' ≠ 0) (hm : m q' ≠ 0)
    (hcost : height k'+height q'+dist τ (k+q) (k'+q') ≤ 4*t) :
    Faces d τ t k q := by
  have ht := hs.tpos
  have hu := height_nonneg k'
  have hv := height_nonneg q'
  have hd := dist_nonneg hs.tau.le (k+q) (k'+q')
  have he := compatible (hw.crossing k' q' hf hm) hs.tau (by positivity)
    (by linarith only [hs.tiny,ht] : 10^24*(4*t) ≤ τ^2)
    (by change height k' ≤ _;linarith) (by change height q' ≤ _;linarith)
    (hk.trans (by linarith)) (hq.trans (by linarith)) (by rw [dist_comm];linarith)
  have hh : 10^22*(4*t)/τ ≤ d := by
    rw [show 10^22*(4*t)/τ=4*10^22*(t/τ) by ring]
    linarith only [hs.dx,hs.factor,hs.rpos]
  exact (he.enlarge hh).imp (hw.trace hs hk hq hf hm) (hw.trace hs hq hk hf hm)

theorem Window.lifted (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hk : Thin (2*t) k) (hq : Thin (2*t) q)
    (he : liftedRaw Z f m r τ (k+q) i ≠ 0) : Faces d τ t k q := by
  let k' := (closest τ (k+q)).1
  let q' := (closest τ (k+q)).2
  have hb := closest_le τ (k+q) (k,q)
  have hc : height k'+height q'+dist τ (k+q) (k'+q') ≤ 4*t := by
    change _ ≤ height k + height q + dist τ (k+q) (k+q) at hb
    change height k ≤ 2*t at hk
    change height q ≤ 2*t at hq
    rw [dist_zero,add_zero] at hb
    exact hb.trans (by linarith)
  have hv := hw.toSector.range_raw (k+q) i
  have ha : datumAt Z f m i k' q' ≠ 0 :=
    ((lt_of_le_of_ne hv.1 (Ne.symm he)).trans_le hv.2).ne'
  rw [unfold_datum] at ha
  by_cases hi : f k'*m q' = 0
  · rw [hi,zero_mul,zero_add] at ha
    have hz := left_ne_zero_of_mul ha
    rw [add_comm k' q',add_comm (height k')] at hc
    exact hw.from_close hs hk hq (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) hc
  exact hw.from_close hs hk hq (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi) hc

theorem reconstruct (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hk : Thin (2*t) k) (hq : Thin (2*t) q) (i : Site L) :
    |patched Z f m k q i - liftedRaw Z f m r τ (k+q) i| ≤
      10^34 * Jet.weight r τ t δ := by
  by_cases he : Faces d τ t k q
  · rcases he with hc|hc
    · exact matched hs hc hw i
    rw [patched_flip,add_comm k q]
    exact matched hs hc hw i
  have h₁ : patched Z f m k q i = 0 := by_contra fun h₀ => he (hw.active hk hq h₀)
  have h₂ : liftedRaw Z f m r τ (k+q) i = 0 := by_contra fun h₀ => he (hw.lifted hs hk hq h₀)
  rw [h₁,h₂,sub_zero,abs_zero]
  exact mul_nonneg (by norm_num) hs.weight_pos.le

end Jet
end Moat
