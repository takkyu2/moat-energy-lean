module

public import Moat.PrismPhase

/-! # A shift estimate with momentum-dependent majorants
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Prism

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {I J : Type} [Fintype I] [Fintype J] {M : Family L I J}
theorem localized {A : Site L → Site L → ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hu : ‖ψ‖ = 1) (hm : Free M) (h : Buffer Z Y)
    (W : VectorMask L I J) (hc : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ B)
    (he : ∀ P l, l ∈ B → ∀ q ∈ T, pad Z Y l (P-q) ≠ 0 → (∑ i, ∑ j, |W i j l q|) ≤ A P l)
    (hA : ∀ P, ∑ l ∈ B, A P l ^2 ≤ a)
    (hc₂ : ∀ q ∈ T, ∑ l ∈ B, (∑ i, ∑ j, |W i j l q|)^2 ≤ D) :
    (rect (bundle ψ M (smear Z W)) S T)^2 ≤
      (8*a + 2*D/Z.card * occ ψ T) * occ ψ S := by
  let F (l : B) := cut S (mark Z l)
  let G (l : B) (p : I × J) := cut T (W p.1 p.2 l)
  have hz (l : B) (q : Site L) (hq : q ∉ T) (i : I × J) : G l i q = 0 := by
    simp [G,cut,hq]
  have ho (P : Site L) (l : B) (q : Site L) (hg : pad Z Y l (P-q) ≠ 0) :
      ∑ i, (G l i q)^2 ≤ A P l ^2 := by
    by_cases hh : q ∈ T
    · have h₀ : ∑ i, |G l i q| ≤ A P l := by
        simpa only [G,cut,ite_eq_left hh,Fintype.sum_prod_type] using he P _ l.property _ hh hg
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₀ 2)
      simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s:=univ)
        (f:=fun i => |G l i q|) (fun _ _ => abs_nonneg _)
    simpa [hz _ _ hh] using sq_nonneg (A P l)
  have hf (l : B) (k : Site L) (hk : F l k ≠ 0) : 1 ≤ pad Z Y l k := by
    apply h.reproduce l k
    intro hn
    simp [F,cut,hn] at hk
  have hd := projected (f:=F) (g:=G) (p:=fun l : B => pad Z Y l) hm.stack hu (fun l k => pad_nonneg Z Y l k) hf
    (fun l => h.coupling l) (by positivity : 0 ≤ 4*(Z.card:ℝ)*a) (fun P => phase h P (ho P) (hA P))
  have h₁ : ∑ l, Spectral.mass ψ (F l) ≤ Z.card * occ ψ S := by
    rw [show (∑ l, Spectral.mass ψ (F l)) =
      ∑ l ∈ B, Spectral.mass ψ (cut S (mark Z l)) from
      sum_coe_sort B (fun l => Spectral.mass ψ (cut S (mark Z l)))]
    simpa only [one_pow,mul_one] using
      aggregate ψ B (mark Z) (S:=S) (fun k hk => mark_sq Z k (hc _ hk))
  have h₂ : ∑ l, ∑ i, Spectral.mass ψ (G l i) ≤ D*occ ψ T := by
    have hs (q : Site L) : ∑ z : B × (I × J), (G z.1 z.2 q)^2 ≤ D := by
      by_cases hh : q ∈ T
      · rw [Fintype.sum_prod_type]
        refine le_trans ?_ (hc₂ q hh)
        rw [←sum_coe_sort B (fun l => (∑ i, ∑ j, |W i j l q|)^2)]
        apply sum_le_sum
        intro l _
        have hh' := sum_sq_le_sq_sum_of_nonneg (s:=univ)
          (f:=fun i => |G l i q|) (fun _ _ => abs_nonneg _)
        simpa only [sq_abs,Fintype.sum_prod_type,G,cut,ite_eq_left hh] using hh'
      simpa [hz _ _ hh] using hD
    simpa only [Fintype.sum_prod_type] using sum_mass_le ψ
      (fun z : B × (I × J) => G z.1 z.2) (S:=T) (fun _ _ hq => hz _ _ hq _) hs
  have h₃ : (∑ l, line (stack M) ψ (F l) (G l)) =
      rect (bundle ψ M (smear Z W)) S T * Z.card := by
    rw [smear_rect ψ M W Z hc,div_mul_cancel₀ _ h.1.ne']
    simp only [line,F,G,Fintype.sum_prod_type,stack]
    exact sum_coe_sort B (fun l => ∑ i, ∑ j, bill (Spectral.atom ψ (fun x => M x i j))
      (rank (cut S (mark Z l)) (cut T (W i j l))))
  rw [h₃,mul_pow] at hd
  have h₄ := h.1
  have ht := occ_nonneg ψ T
  rw [←mul_le_mul_iff_left₀ (show 0 < (Z.card:ℝ)^2 by positivity)]
  refine hd.trans ((mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 2))) h₁ (sum_nonneg fun _ _ => mass_nonneg ..)
    (by positivity)).trans_eq ?_)
  field_simp
  ring

end Prism
end Moat
