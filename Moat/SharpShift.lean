module

public import Moat.Reproducer
public import Moat.LocalizedTransfer

/-! # Sharp shift estimate retaining the commutator phase volume
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]


variable {S T R B Z Y : Finset (Site L)} {M : Family L I J} {ψ : Wave (Site L)} {A : ℝ}

theorem Buffer.phase (h : Buffer Z Y) {g : B → I → Site L → ℝ}
    (hf : ∀ l q, q ∉ T → ∀ i, g l i q = 0) (ho : ∀ l q, ∑ i, (g l i q)^2 ≤ A^2)
    (P : Site L) :
    phaseVolume (fun l : B => pad Z Y l) g P ≤ 4 * Z.card * T.card * A^2 := by
  rw [phaseVolume,sum_comm]
  rw [←sum_subset (subset_univ T) (by
    intro q _ hq
    simp only [hf _ _ hq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,mul_zero])]
  have he (q : Site L) :
      ∑ l : B, pad Z Y l (P-q) * ∑ i, (g l i q)^2 ≤ 4*Z.card * A^2 := by
    refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ho l q)
      (pad_nonneg Z Y l (P-q))).trans ?_
    rw [←sum_mul,sum_coe_sort B (fun l => pad Z Y l (P-q))]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h.2.1) (sq_nonneg _)
    rw [←h.total (P-q)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pad_nonneg ..
  refine (sum_le_sum fun q _ => he q).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem weighted_smear {D : ℝ} (hD : 0 ≤ D) (hu : ‖ψ‖ = 1) (hm : Free M) (h : Buffer Z Y)
    (W : VectorMask L I J) (hc : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ B)
    (he : ∀ l ∈ B, ∀ q ∈ T, (∑ i, ∑ j, |W i j l q|) ≤ A)
    (hc₂ : ∀ q ∈ T, ∑ l ∈ B, (∑ i, ∑ j, |W i j l q|)^2 ≤ D) :
    (rect (bundle ψ M (smear Z W)) S T)^2 ≤
      (8*T.card * A^2 + 2*D/Z.card * occ ψ T) * occ ψ S := by
  let F (l : B) := cut S (mark Z l)
  let G (l : B) (p : I × J) := cut T (W p.1 p.2 l)
  have hz (l : B) (q : Site L) (hq : q ∉ T) (i : I × J) : G l i q = 0 := by
    simp [G,cut,hq]
  have ho (l : B) (q : Site L) : ∑ i, (G l i q)^2 ≤ A^2 := by
    by_cases hh : q ∈ T
    · have h₀ : ∑ i, |G l i q| ≤ A := by
        simpa only [G,cut,ite_eq_left hh,Fintype.sum_prod_type] using he _ l.property _ hh
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₀ 2)
      simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s:=univ)
        (f:=fun i => |G l i q|) (fun _ _ => abs_nonneg _)
    simpa [hz _ _ hh] using sq_nonneg A
  have hf (l : B) (k : Site L) (hk : F l k ≠ 0) : 1 ≤ pad Z Y l k := by
    apply h.reproduce l k
    intro hn
    simp [F,cut,hn] at hk
  have hd := projected (f:=F) (g:=G) (p:=fun l : B => pad Z Y l) hm.stack hu (fun l k => pad_nonneg Z Y l k) hf
    (fun l => h.coupling l) (by positivity : 0 ≤ 4*(Z.card:ℝ)*T.card*A^2) (h.phase hz ho)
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

theorem sharp_smear (hu : ‖ψ‖ = 1) (hm : Free M) (h : Buffer Z Y)
    (W : VectorMask L I J) (hc : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ B)
    (he : ∀ l ∈ B, ∀ q ∈ T, (∑ i, ∑ j, |W i j l q|) ≤ A) :
    (rect (bundle ψ M (smear Z W)) S T)^2 ≤
      A^2 * (8*T.card + 2*(B.card:ℝ)/Z.card * occ ψ T) * occ ψ S := by
  have h₂ (q : Site L) (hq : q ∈ T) :
      ∑ l ∈ B, (∑ i, ∑ j, |W i j l q|)^2 ≤ (B.card:ℝ)*A^2 := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=B)
      (fun l hl => pow_le_pow_left₀ (by positivity) (he l hl q hq) 2)
  exact (weighted_smear (by positivity) hu hm h W hc he h₂).trans_eq (by ring)

end Localized
end Moat
