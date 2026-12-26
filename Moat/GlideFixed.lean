module

public import Moat.GlideCore

/-! # Total-momentum multipliers and means of first increments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Glide
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}


def Around (V U : Site L → Site L → ℝ) (τ t : ℝ) : Prop :=
  ∀ P i, V P i ≠ 0 → ∃ Q, SpanPair.dist τ P Q ≤ t ∧ SpanPair.dist τ P Q ≤ τ^2/10000 ∧ U Q i ≠ 0

theorem multiplier (p : Sector r τ Z f g) (h : Blur τ a Y) (hat : a ≤ t)
    (ha : 10^4*a ≤ τ^2) (hl : 1 ≤ t*L)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1)
    (hw : Around U (liftAt Z f g r τ) τ t) (hA : 0 ≤ A) (he : ∀ P, ∑ i, U P i^2 ≤ A^2) :
    |rect (bundle ψ M (smear Y (Lens.raw U))) S R| ≤
      10^70*A*fare ψ S R τ t a := by
  refine estimate (W:=fun P _ i => U P i) h hat hl hr hm hu ?_ hA
    (fun _ P _ _ c _ => Track.fixed _ P c U (sq_nonneg _) (he P))
  intro P q hv
  obtain ⟨hq,k,hk,z,hz,rfl,i,hi⟩ := hv
  obtain ⟨Q,h₁,h₂,h₃⟩ := hw _ _ hi
  have ht := h.size.trans_le hat
  have hk' : Thin t k := mem_shell.mp (hs hk)
  have hq' : Thin t q := mem_shell.mp (hr hq)
  exact ⟨p.anchor h₃ h₁ h₂ hk' hq' ((h.shift _ hz _).trans (by linarith)),
    h.near hz hat (by linarith [h.size]) hk' hq'⟩

theorem outer (p : Sector r τ Z f g) (h : Blur τ a Y) (hat : a ≤ t)
    (ha : 10^4*a ≤ τ^2) (hl : 1 ≤ t*L)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1) :
    |rect (bundle ψ M (smear Y (Lens.raw (liftAt Z f g r τ)))) S R| ≤
      10^70*2*fare ψ S R τ t a :=
  multiplier p h hat ha hl hs hr hm hu (fun P _ he => ⟨P,by rw [dist_zero];linarith [h.size],
    by rw [dist_zero];positivity,he⟩) (by norm_num) (fun P => (p.norm P).trans_eq (by norm_num))

def diff (X : Finset (Site L)) (U : Site L → Site L → ℝ) (P i : Site L) :=
  (∑ z ∈ X, (U P i-U (P+z) i))/(X.card:ℝ)

omit [NeZero L] in
theorem raw_diff (hx : 0 < (X.card:ℝ)) (U : Site L → Site L → ℝ) :
    Lens.raw U - smear X (Lens.raw U) = Lens.raw (Glide.diff X U) := by
  funext i j k q
  simp only [Pi.sub_apply,smear_value,Lens.raw,Glide.diff,add_right_comm k _ q,
    sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hx.ne']

theorem diff_bound (hx : 0 < (X.card:ℝ))
    (h : ∀ z ∈ X, ∑ i, (U P i-U (P+z) i)^2 ≤ A) :
    ∑ i, (Glide.diff X U P i)^2 ≤ A := by
  have hm (i : Site L) : (∑ z ∈ X, (U P i-U (P+z) i))^2 ≤
      (X.card:ℝ)*∑ z ∈ X, (U P i-U (P+z) i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) (fun z => U P i-U (P+z) i)
  simp only [Glide.diff,div_pow,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun i _ => hm i).trans ?_
  rw [←mul_sum,sum_comm]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum h) hx.le).trans_eq
    (by rw [sum_const,nsmul_eq_mul];ring)

omit [NeZero L] in
theorem diff_around (h : Blur τ b X) (hbt : b ≤ t) (hb : 10^4*b ≤ τ^2)
    (U : Site L → Site L → ℝ) : Around (Glide.diff X U) U τ t := by
  intro P i hi
  have ht := h.size.trans_le hbt
  by_cases he : U P i = 0
  · by_contra hn
    exact hi (by
      rw [Glide.diff,sum_eq_zero,zero_div]
      intro z hz
      have hm : U (P+z) i = 0 := by
        by_contra hc
        have hs := h.shift z hz P
        rw [dist_comm] at hs
        exact hn ⟨P+z,hs.trans hbt,by linarith,hc⟩
      rw [he,hm,sub_zero])
  exact ⟨P,by rw [dist_zero];exact ht.le,by rw [dist_zero];positivity,he⟩

theorem changing (p : Sector r τ Z f g) (h : Blur τ a Y) (hat : a ≤ t)
    (ha : 10^4*a ≤ τ^2) (hl : 1 ≤ t*L) (h' : Blur τ b X) (hbt : b ≤ t) (hb : 10^4*b ≤ τ^2)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1) :
    |rect (bundle ψ M (smear Y (Lens.raw (liftAt Z f g r τ) -
      smear X (Lens.raw (liftAt Z f g r τ))))) S R| ≤
      10^70*(10^34*(b/(r*τ)))*fare ψ S R τ t a := by
  have hτ := h.theta
  have h₀ := p.window.1
  have hb' := h'.size
  rw [raw_diff h'.pos]
  refine multiplier p h hat ha hl hs hr hm hu (diff_around h' hbt hb _) (by positivity) ?_
  intro P
  refine diff_bound h'.pos ?_
  intro z hz
  refine (p.increment P (P+z)).trans ?_
  rw [mul_pow,show ((10:ℝ)^34)^2=10^68 from (pow_mul _ 34 2).symm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (dist_nonneg hτ.le ..)
    (by positivity)) (div_le_div_of_nonneg_right (by rw [dist_comm];exact h'.shift z hz P)
      (by positivity)) 2) (by positivity)

end Glide
end Moat
