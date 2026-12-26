module

public import Moat.ShearTurn
public import Moat.SpanFit
public import Moat.TrackSites

/-! # A global stability constant for a transverse reference pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}


open Moat.Shear Moat.SpanPair

def factor (α : ℝ) := 1 + 10^11 / α^2

theorem factor_min (α : ℝ) : 1 ≤ factor α :=
  le_add_of_nonneg_right (by positivity)

omit [NeZero L] in
theorem diameter (k q : Site L) : gap k q ≤ 8 := by
  rw [gap,stepDist,stepDist]
  linarith only [abs_sub (Chords.c k.1) (Chords.c q.1),abs_sub (Chords.c k.2) (Chords.c q.2),
    abs_sub (s k.1) (s q.1),abs_sub (s k.2) (s q.2),
    c_range k.1,c_range k.2,s_range k.1,s_range k.2,
    c_range q.1,c_range q.2,s_range q.1,s_range q.2]

theorem match_pair {l v : Site L} {o : Bool} (hα : 0 < α) (ht : 0 ≤ t)
    (ha : jac o k ≤ α/4) (hb : α ≤ jac o l)
    (hk : height k ≤ t) (hl : height l ≤ t) (hv : height v ≤ t) (hq : height q ≤ t)
    (he : gap (k+l) (v+q) ≤ 4*t) :
    Fit (factor α*t) k l v q := by
  have hu : α ≤ 1 := hb.trans (s_range _)
  have hr := hα.trans_le hb
  by_cases hh : 10^8 * (9*t) ≤ α^2
  · let w := k+l-q
    have hw : gap w v ≤ 8*t := by
      have hm := gap_shift (k+l) (v+q) (-q)
      rw [add_neg_cancel_right] at hm
      rw [show w = k+l + -q from sub_eq_add_neg ..]
      linarith only [hm,he]
    have hw' := change_g w v
    have hs := fit (r:=jac o l) (t:=9*t) (k:=turn o k) (l:=turn o l)
      (k':=turn o w) (l':=turn o q) (by positivity) (hh.trans (pow_le_pow_left₀ hα.le hb 2))
      (by change height _ ≤ _;rw [turn_height];linarith only [hk,ht])
      (by change height _ ≤ _;rw [turn_height];linarith only [hl,ht])
      hr (ha.trans (by change α/4 ≤ jac o l/4; gcongr)) rfl
      (by change height _ ≤ _;rw [turn_height];linarith only [hv,hw,hw',ht])
      (by change height _ ≤ _;rw [turn_height];linarith only [hq,ht])
      (by rw [←turn_add,←turn_add,sub_add_cancel])
    simp only [Fit,turn_gap] at hs
    have hf : 1000000 * (9*t) / jac o l + 8*t ≤ factor α*t := by
      have hf := div_le_div_of_nonneg_left (show 0 ≤ 1000000*(9*t) by positivity)
        (show 0 < α^2 by positivity) ((pow_le_of_le_one hα.le hu (by decide : 2 ≠ 0)).trans hb)
      refine (add_le_add hf le_rfl).trans ?_
      rw [factor]
      field_simp
      linarith only [mul_le_of_le_one_right ht (pow_le_one₀ hα.le hu (n:=2)),ht]
    rcases hs with h|h
    · exact Or.inl (by linarith only [hf,h,hw,gap_tri k w v])
    exact Or.inr (by linarith only [hf,h,hw,gap_tri l w v])
  refine Or.inl ((add_le_add (diameter ..) (diameter ..)).trans ?_)
  rw [factor,add_mul,div_mul_eq_mul_div]
  have hm : 8+8 ≤ 10^11*t/α^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hh,ht]
  exact hm.trans (le_add_of_nonneg_left (by positivity))

def Origin (α d : ℝ) (P : Site L) :=
  ∃ o k l, jac o k ≤ α/4 ∧ α ≤ jac o l ∧
    height k ≤ d ∧ height l ≤ d ∧ gap P (k+l) ≤ d

omit [NeZero L] in
theorem Origin.mono (h : Origin α d p) (hd : d ≤ t) : Origin α t p := by
  obtain ⟨o,k,l,ha,hb,hk,hl,hp⟩ := h
  exact ⟨o,k,l,ha,hb,hk.trans hd,hl.trans hd,hp.trans hd⟩

theorem cluster {V : Site L → Prop} (hα : 0 < α) (ht : 0 ≤ t)
    (hh : ∀ q, V q → Origin α t p ∧ height q ≤ t ∧
      ∃ v, height v ≤ t ∧ gap p (v+q) ≤ 2*t) :
    Track.Cluster V (factor α) t := by
  by_cases hn : ∃ q, V q
  · obtain ⟨q,hq⟩ := hn
    obtain ⟨o,k,l,ha,hb,hk,hl,hp⟩ := (hh q hq).1
    refine ⟨{k,l},(card_insert_le ..).trans (by simp),fun q hq => ?_⟩
    obtain ⟨_,hg,v,hv,he⟩ := hh q hq
    exact (match_pair hα ht ha hb hk hl hv hg (by
      linarith only [gap_tri (k+l) p (v+q),gap_comm (k+l) p,hp,he,ht])).center
  exact ⟨∅,by simp,fun q h => (hn ⟨q,h⟩).elim⟩

end Fringe
end Moat
