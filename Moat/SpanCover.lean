module

public import Moat.SpanTips

/-! # Finite cover of the visible second leg, with absolute constants
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


def Cross (τ : ℝ) (k l : Site L) :=
  |s k.2| ≤ |s l.2|/4 ∧ τ ≤ |s l.2| ∧ |s l.2| ≤ 16*τ

def Either (τ : ℝ) (k l : Site L) := Cross τ k l ∨ Cross τ l k

def Close (τ a : ℝ) (k l : Site L) :=
  Thin a k ∧ Thin a l ∧ Thin (τ^2) k ∧ Thin (τ^2) l ∧ Cross τ k l

theorem compatible (h : Cross τ k l) (hτ : 0 < τ)
    (ht : 0 ≤ t) (ht' : 10^24*t ≤ τ^2) (hk : Thin t k) (hl : Thin t l)
    (hk' : Thin t k') (hl' : Thin t l') (hp : dist τ (k+l) (k'+l') ≤ t) :
    Fit (10^22*t/τ) k l k' l' :=
  stable ht ht' hk hl h.1 rfl hτ h.2.1 h.2.2 hk' hl' hp

theorem inside (h : Close τ (100*t) k l) (hτ : 0 < τ) (ht : 0 < t)
    (hk' : Thin t k') (hl' : Thin t l') (hp : dist τ (k+l) (k'+l') ≤ 100*t)
    (hp' : dist τ (k+l) (k'+l') ≤ τ^2/100) :
    ∃ v ∈ ({k,l,-k} : Finset (Site L)), gap l' v ≤ 10^46*(t/τ) := by
  obtain ⟨hk,hl,hk₀,hl₀,h⟩ := h
  have ht₁ : t ≤ 100*t := by linarith
  by_cases he : 10^24*(100*t) ≤ τ^2
  · obtain ⟨v,hv,hh⟩ := (compatible h hτ (by positivity) he hk hl
      (hk'.trans ht₁) (hl'.trans ht₁) hp).center
    refine ⟨v,by simp at hv ⊢;tauto,hh.trans ?_⟩
    rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by linarith) hτ.le
  have hr := hτ.trans_le h.2.1
  have hτ' := h.2.1.trans (s_range _)
  have hx := rim_any hr (pow_le_pow_left₀ hτ.le h.2.1 2) hk₀ hl₀
    h.1 rfl hτ h.2.1 hp' ht hk' hl'
  have h₁ : τ ≤ 10^26*(t/τ) := by
    rw [←mul_div_assoc,le_div_iff₀ hτ]
    linarith only [he]
  have h₂ : t ≤ t/τ := (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right ht.le hτ')
  have ha : |s l'.2| ≤ 10^41*(t/τ) := by
    have hb := div_le_div_of_nonneg_left ht.le hτ h.2.1
    rw [mul_div_assoc] at hx
    linarith only [hx,hb,h.2.2,h₁,h₂,ht]
  have hb : |s k.2| ≤ 10^41*(t/τ) := by linarith only [h.1,h.2.2,h₁,h₂,ht]
  have hc : 1500*(10^41*(t/τ)) ≤ 10^46*(t/τ) := by linarith only [h₂,ht]
  rcases axis_disks hb ha (by linarith only [h₂,ht] : 100*t ≤ _) hk (hl'.trans ht₁) with hh|hh
  · exact ⟨k,by simp,hh.trans hc⟩
  exact ⟨-k,by simp,hh.trans hc⟩

def Anchor (τ t : ℝ) (P : Site L) :=
  ∃ k l, Close τ (100*t) k l ∧ dist τ P (k+l) ≤ 50*t ∧ dist τ P (k+l) ≤ τ^2/200

def Nearby (τ t : ℝ) (P q : Site L) :=
  ∃ k, Thin t k ∧ Thin t q ∧ dist τ P (k+q) ≤ 50*t ∧ dist τ P (k+q) ≤ τ^2/200

theorem cluster {V : Site L → Prop} (hτ : 0 < τ) (ht : 0 < t)
    (he : ∀ q, V q → Anchor τ t P ∧ Nearby τ t P q) :
    Cluster V (10^46) (t/τ) := by
  by_cases hn : ∃ q, V q
  · obtain ⟨q,hq⟩ := hn
    obtain ⟨k,l,h,hp,hp'⟩ := (he q hq).1
    refine ⟨{k,l,-k},?_,fun v hv => ?_⟩
    · exact (card_insert_le ..).trans (by
        have hh := card_insert_le l ({-k} : Finset (Site L))
        rw [card_singleton] at hh
        omega)
    obtain ⟨k',hk',hv',h₁,h₂⟩ := (he v hv).2
    have hh := dist_tri hτ.le (k+l) P (k'+v)
    rw [dist_comm _ _ P] at hh
    exact inside h hτ ht hk' hv' (by linarith only [hh,hp,h₁]) (by linarith only [hh,hp',h₂])
  exact ⟨∅,by simp,fun q h => False.elim (hn ⟨q,h⟩)⟩

end SpanPair
end Moat
