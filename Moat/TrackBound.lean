module

public import Moat.TrackRows

/-! # Local Parseval applied after the rectangular finite-difference expansion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Track
open Moat.Chords Moat.Localized Moat.Spectral Moat.Dual
variable {L H : ℕ} [NeZero L] {I : Type} [Fintype I]
    {c p k q z : Site L} {Z S R : Finset (Site L)}
    {T : Family L Unit I} {ψ : Wave (Site L)}
    {a b d r t s u v w A D : ℝ}


variable {C : Site L → Finset (Site L)} {W : Site L → Site L → I → ℝ}
    {e : Site L → ℝ} {B : ℝ}


theorem covered (hc : ∀ c, Lens.cover Z (Lens.one (box H c R)) e D) (y : Key L H) :
    Lens.cover Z (band R y) e D := by
  obtain ⟨hd,he,w,hw,ha,h⟩ := hc y.1
  refine ⟨hd,he,w,hw,ha,fun a q hq hz => h _ _ ?_ hz⟩
  have ht : q ∈ box H y.1 R := by_contra fun hn => hq (dead hn)
  simp [Lens.one,cut,ht]

/-- No factor depending on the number of lattice points per cell remains. -/
theorem estimate (hH : 0 < H) (hh : H ≤ L) (hz : 0 < (Z.card:ℝ)) (hm : Free T)
    (hu : ‖ψ‖ = 1) (hr : Reads H C Z S R W) (hB : 0 ≤ B)
    (hc : ∀ p, ((C p).card:ℝ) ≤ B*H^2) (hA : 0 ≤ A)
    (hw : ∀ p, ∀ c ∈ C p, ∀ x y : Ix H, ∑ i, diff c x y (fun q => W p q i)^2 ≤ A)
    (hg : ∀ c, Lens.cover Z (Lens.one (box H c R)) e D)
    (ha : ∀ c : Site L, ((box H c R).card:ℝ) ≤ a) (ha' : 0 ≤ a) :
    (rect (bundle ψ T (smear Z (mask W))) S R)^2 ≤
      occ ψ S * (16*B*A*(2*a + D*Lens.amount ψ R e)) := by
  have hd := (hg 0).1
  have he := (hg 0).2.1
  have hv := volume_pos L
  have ht := Lens.shifted_bound hz (span hc hA hw) hm hu (Lens.one S) (covered hg)
    (by positivity) (row hh ha)
  rw [exact_line hh hr,Lens.whole_mass,mul_pow] at ht
  rw [←mul_le_mul_iff_right₀ (by positivity : 0 < ((H:ℝ)^4)^2)]
  refine ht.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (normal hh he ψ R) (by positivity))) (occ_nonneg ψ S)).trans_eq ?_)
  field_simp
  ring

end Track
end Moat
