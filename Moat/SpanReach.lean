module

public import Moat.SpanAnchor

/-! # A visibility bound on the transverse sine, including momenta shifted inside a cell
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


open Moat.Pane
variable {Q : Site L}


theorem Anchor.sine (ha : Anchor τ t P) (hτ : 0 < τ) (ht : 0 < t)
    (hn : Nearby τ t P q) : |s q.2| ≤ 10^14*τ+100*t/τ := by
  obtain ⟨k,l,⟨_,_,hk,hl,hx⟩,_,hp⟩ := ha
  obtain ⟨v,hv,hq,_,he⟩ := hn
  have hh := dist_tri hτ.le (k+l) P (v+q)
  rw [dist_comm τ _ P] at hh
  refine (rim_any (hτ.trans_le hx.2.1) (pow_le_pow_left₀ hτ.le hx.2.1 2) hk hl
    hx.1 rfl hτ hx.2.1 (by linarith only [hp,he,hh]) ht hv hq).trans (add_le_add ?_ ?_)
  · linarith only [hx.2.2,hτ]
  exact div_le_div_of_nonneg_left (by positivity) hτ hx.2.1

omit [NeZero L] in
theorem Either.sine (h : Either τ k l) : |s k.2| ≤ 16*τ ∧ |s l.2| ≤ 16*τ := by
  rcases h with h|h <;> constructor <;> linarith only [h.1,h.2.2,abs_nonneg (s l.2),abs_nonneg (s k.2)]

theorem Sector.scene_anchor (h : Sector r τ Z f g) (ht : 0 < t) (ht' : 100*t ≤ τ^2)
    (hk : Thin t k) (hq : Thin t q) (hp : dist τ (P-q) k ≤ t)
    (hn : scene Z f g P q i ≠ 0) : Anchor τ t P ∧ height (P-q) ≤ 20*t := by
  have hm : datumAt Z f g i (P-q) q ≠ 0 := fun he => hn (by
    rw [datumAt,sub_add_cancel] at he
    rw [scene,he,zero_div])
  have he := h.active hm
  have hx := components h.pos hp
  have hy : |s k.2| ≤ 17*τ := by
    have hv := (le_add_of_nonneg_left (abs_nonneg _) : |s (P-q).2-s k.2| ≤
      stepDist (P-q).2 k.2).trans hx.2
    have hh : t/τ ≤ τ := (div_le_iff₀ h.pos).mpr (by linarith)
    linarith only [hv,hh,he.sine.1,abs_sub_abs_le_abs_sub (s k.2) (s (P-q).2),
      abs_sub_comm (s k.2) (s (P-q).2)]
  have hb := slide h.pos hy (by linarith : t ≤ τ^2) hp
  change height k ≤ t at hk
  change height q ≤ t at hq
  have h₀ : dist τ P (P-q+q) = 0 := by rw [sub_add_cancel,dist_zero]
  refine ⟨to_anchor he ?_ ?_ ?_ ?_ ?_ ?_,?_⟩ <;> linarith only [hb,hk,hq,h₀,ht,ht']

theorem Sector.error_anchor (h : Sector r τ Z f g) (ht : 0 < t) (ht' : 10^4*t ≤ τ^2)
    (hk : Thin t k) (hq : Thin t q) (hp : dist τ (P-q) k ≤ t)
    (hp' : dist τ P (k+q) ≤ t)
    (hn : Pane.error Z f g (liftAt Z f g r τ) P q i ≠ 0) :
    Anchor τ t P ∧ radius (P-q) q ≤ 10^16*t := by
  change height q ≤ t at hq
  by_cases he : scene Z f g P q i ≠ 0
  · have hx := h.scene_anchor ht (by linarith) hk hq hp he
    exact ⟨hx.1,show height (P-q)+height q ≤ _ by linarith only [ht,hq,hx.2]⟩
  have ha := h.anchor (Q:=P) (i:=i) (fun hh => hn (by
    rw [Pane.error,hh,not_ne_iff.mp he,sub_zero])) (by rw [dist_zero];exact ht.le)
    (by rw [dist_zero];positivity) hk hq (hp'.trans (by linarith))
  have hh : Nearby τ t P k :=
    ⟨q,hq,hk,by rw [add_comm];linarith,by rw [add_comm];linarith⟩
  have hy : |s k.2| ≤ 10^15*τ := by
    have hv : 100*t/τ ≤ τ := (div_le_iff₀ h.pos).mpr (by linarith)
    linarith only [ha.sine h.pos ht hh,hv,h.pos]
  have hb := slide h.pos hy (by linarith : t ≤ τ^2) hp
  change height k ≤ t at hk
  exact ⟨ha,show height (P-q)+height q ≤ _ by linarith only [ht,hq,hb,hk]⟩

end SpanPair
end Moat
