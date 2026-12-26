module

public import Moat.RelayRect

/-! # Uniform price of undoing the blur on the low radial shells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Relay
open Moat.Dual Moat.Spectral Moat.Localized Moat.Aperture Moat.Chords Moat.Across

variable {L : ℕ} [NeZero L] {I J A X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype X]
    {D C r d t a b : ℝ} {v : Site L → I → Ink L}
    {M : Family L Unit I} {ψ : Wave (Site L)} {N : ℕ} {rep : Repulsion}
    {p f : I → Site L → ℝ} {g : Site L → ℝ}

open Moat.Pane Moat.Cloud Moat.SpanPair
variable {S R Z Y : Finset (Site L)} {k q z i : Site L} {τ : ℝ}

variable {m : Site L → ℝ} {T : Family L Unit (Site L)} {w h : ℝ} {j : ℕ}


theorem compare (p : Sector r τ Z m g) (hψ : State rep N ψ)
    (ht : 0 < t) (ht' : t ≤ r*τ) (R : Finset (Site L)) (j : ℕ) :
    t/(r*τ)*rankFee L r t (occ ψ R) ≤ t*Glide.speed L N j r τ := by
  have hτ := p.pos
  have hr := p.window.1
  have hv := volume_pos L
  have hx : √(r*t*volume L) ≤ r*τ*√(volume L/τ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hr.le) hv.le).trans_eq
      (by field_simp)
  have hy := (sqrt_le_sqrt (occ_le hψ R)).trans
    (le_mul_of_one_le_left (sqrt_nonneg _) (show 1 ≤ (j:ℝ)+1 by simp))
  rw [rankFee,Glide.speed,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc t,
    add_mul,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx,hy]) ht.le

theorem movement (p : Sector r τ Z m g) (hψ : State rep N ψ) (hm : Free T)
    (h : Glide.Blur τ t Y) (ht : t ≤ r*τ) (hr : r ≤ 1/1000) (hl : 1 ≤ t*L)
    (hR : R ⊆ shell L t) (hz : z ∈ Y) (j : ℕ) :
    |rect (bundle ψ T (Relay.delta Z m g z)) S R| ≤
      10^11*t*Glide.speed L N j r τ * √(occ ψ S) := by
  have hr' := p.window.1
  have hτ := p.pos
  have hu := h.size
  have hv := ht.trans (mul_le_of_le_one_right hr'.le p.top)
  have h₁ (k : Site L) : gap (k+z) k ≤ t/τ :=
    gap_le hτ p.top (h.shift z hz k)
  have h₂ : t/τ ≤ r := (div_le_iff₀ hτ).mpr ht
  have h₃ (k : Site L) : |Relay.step m z k| ≤ 10*(t/(r*τ)) := by
    rw [Relay.step,abs_sub_comm]
    exact (p.inner.2.2 _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁ k) (by norm_num)) hr'.le).trans_eq (by ring))
  have h₄ (k : Site L) : ∑ i, (frontDiff Z g z i k)^2 ≤ (10^7*(t/(r*τ)))^2 := by
    have hm := div_le_div_of_nonneg_right (h₁ k) hr'.le
    rw [show t/τ/r = t/(r*τ) by ring] at hm
    have hn := gap_nonneg (k+z) k
    exact (front_diff p.window p.outer k z).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hm (by positivity)) 2)
  rw [Relay.delta,both_rect]
  have ha := first hψ.unit hm p.window p.outer.1 hR hu (by linarith) hv hl
    (by positivity : 0 ≤ 10*(t/(r*τ))) (fun k (_ : k ∈ S) => h₃ k)
  have hb := second hψ.unit hm p.inner.1
    (fun _ k he => active p.window ((h₁ k).trans h₂) he) hR hu hv hr hl
    (by positivity) h₄ (S:=S)
  refine (abs_add_le ..).trans ((add_le_add ha hb).trans ?_)
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  have he := compare p hψ hu ht R j
  have h₅ := Glide.speed_pos L N j hr' hτ
  linarith only [he,mul_nonneg hu.le h₅]

theorem drift (p : Sector r τ Z m g) (hψ : State rep N ψ) (hm : Free T)
    (ht : 0 < t) (ht' : t ≤ r*τ) (hr : r ≤ 1/1000) (hl : 1 ≤ t*L) (j : ℕ) :
    Side.Charged (bundle ψ T (Glide.source Z m g -
      smear (Glide.tiles L τ t) (Glide.source Z m g))) ψ (shell L t)
      (10^11*t*Glide.speed L N j r τ) := by
  have h := Glide.tiles_blur (L:=L) p.pos p.top ht
    (ht'.trans (by rw [sq];exact mul_le_mul_of_nonneg_right p.small p.pos.le))
  intro S R _ hR
  rw [average h.pos]
  exact avg_bound h.pos (fun _ hz => movement p hψ hm h ht' hr hl hR hz j)

end Relay
end Moat
