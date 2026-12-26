module

public import Moat.JetCell

/-! # Detection of the corrected remainder after a narrow momentum shift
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


open Moat.Track Moat.Localized Moat.Dual Moat.Aperture
variable {H : ℕ} {Y S R : Finset (Site L)} {P : Site L}
    {W : Site L → Site L → Site L → ℝ}


variable {D E : Site L → Prop} {F J : Site L → ℝ} {q' : Site L}

open Moat.Glide

def remainder (Z : Finset (Site L)) (f m : Site L → ℝ) (r τ : ℝ) (P q i : Site L) :=
  patched Z f m (P-q) q i/√(Z.card:ℝ) - liftAt Z f m r τ P i

theorem Window.either (hw : Window r d τ Z f m)
    (he : patched Z f m k q i ≠ 0) : Either τ k q := by
  by_cases h₁ : f k*m q = 0
  · have h₂ : f q*m k ≠ 0 := fun hn => he (by simp [patched,unfold_datum,term,h₁,hn])
    exact Or.inr (hw.crossing q k (left_ne_zero_of_mul h₂) (right_ne_zero_of_mul h₂))
  exact Or.inl (hw.crossing k q (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁))

theorem check_anchor (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hk : Thin t k) (hq : Thin t q) (hp : dist τ (P-q) k ≤ δ*t)
    (hp' : dist τ P (k+q) ≤ δ*t)
    (hn : remainder Z f m r τ P q i ≠ 0) : Anchor τ t P := by
  have ht := hs.tpos
  have hτ := hs.tau
  by_cases he : patched Z f m (P-q) q i = 0
  · exact hw.toSector.anchor (Q:=P) (i:=i)
      (fun hv => hn (by rw [remainder,he,zero_div,hv,sub_zero]))
      (by rw [dist_zero];exact ht.le) (by rw [dist_zero];positivity)
      hk hq (by linarith only [hp',hs.at,ht])
  have ha := hw.either he
  have hx := (components hτ hp).2
  have hy : |s k.2| ≤ 17*τ := by
    have hv := (le_add_of_nonneg_left (abs_nonneg _) : |s (P-q).2-s k.2| ≤
      stepDist (P-q).2 k.2).trans hx
    have hh := hs.step_le.trans (hs.dx.trans (hs.le.trans hs.ratio))
    linarith only [abs_le.mp ((abs_abs_sub_abs_le ..).trans hv),hh,ha.sine.1]
  have hb := slide hτ hy (by linarith only [ht,hs.tiny,hs.at] : δ*t ≤ τ^2) hp
  change height k ≤ t at hk
  change height q ≤ t at hq
  have h₀ : dist τ P (P-q+q) = 0 := by rw [sub_add_cancel,dist_zero]
  refine to_anchor ha ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith only [hb,hk,hq,h₀,ht,hs.tiny,hs.at]

theorem detected (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hy : Blur τ (δ*t) Y) (hS : S ⊆ shell L t) (hR : R ⊆ shell L t)
    (he : Visible Y S R (remainder Z f m r τ) P q) :
    (Anchor τ t P ∧ Nearby τ t P q) ∧ Faces d τ t (P-q) q := by
  obtain ⟨hq,k,hk,z,hz,rfl,i,hi⟩ := he
  have ht := hs.tpos
  have hτ := hs.tau
  have h₁ : Thin t q := mem_shell.mp (hR hq)
  have h₂ : Thin t k := mem_shell.mp (hS hk)
  have h₃ : dist τ (k+q+z-q) k ≤ δ*t := by
    rw [add_right_comm,add_sub_cancel_right]
    exact hy.shift _ hz _
  have hd : δ*t ≤ τ^2/200 := by linarith only [ht,hs.tiny,hs.at]
  have ha := check_anchor hw hs h₂ h₁ h₃ (hy.shift _ hz _) hi
  refine ⟨⟨ha,hy.near hz hs.at hd h₂ h₁⟩,?_⟩
  have hn : Nearby τ t (k+q+z) k := by
    rw [add_comm k q]
    exact hy.near hz hs.at hd h₁ h₂
  have hv : 100*t/τ ≤ τ := (div_le_iff₀ hτ).mpr (by linarith only [ht,hs.tiny])
  have hx : |s k.2| ≤ 10^15*τ := by linarith only [ha.sine hτ ht hn,hv,hτ]
  have hb := slide hτ hx hy.small h₃
  change height k ≤ t at h₂
  change height q ≤ t at h₁
  have hg : Thin (2*t) (k+q+z-q) := by
    change height _ ≤ _
    linarith only [h₂,hb,mul_le_mul_of_nonneg_right hs.small ht.le,ht]
  have hg' : Thin (2*t) q := show height q ≤ _ by linarith only [h₁,ht]
  by_cases hh : patched Z f m (k+q+z-q) q i = 0
  · exact hw.lifted hs hg hg' (i:=i) (fun hl => hi (by
      rw [sub_add_cancel] at hl
      rw [remainder,liftAt,hh,hl,zero_div,sub_zero]))
  exact hw.active hg hg' hh

end Jet
end Moat
