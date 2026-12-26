module

public import Moat.TrackExpansion

/-! # Exact overlap factors in the normal and commutator terms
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

omit [NeZero L] in
theorem dead {y : Key L H} (hq : q ∉ box H y.1 R) : band R y q = 0 := ite_eq_right hq

omit [NeZero L] in
theorem unit (R : Finset (Site L)) (y : Key L H) (q : Site L) :
    band R y q = 0 ∨ band R y q = 1 := by
  rcases take_cases y.2.1 (q-y.1).1.val with h|h <;>
    rcases take_cases y.2.2 (q-y.1).2.val with g|g <;> simp only [band,h,g] <;>
      split <;> norm_num

theorem count (H : ℕ) : (Fintype.card (Ix H × Ix H):ℝ) = 4*H^2 := by
  simp only [Ix,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem overlap (hh : H ≤ L) (R : Finset (Site L)) (q : Site L) :
    ∑ y : Key L H, |band R y q| ≤ 4*H^4 := by
  rw [Fintype.sum_prod_type,←sum_subset (subset_univ (starts H q)) (by
    intro c _ hc
    have hx : q ∉ box H c R := fun h => hc (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    simp [band,hx])]
  refine (sum_le_sum fun c _ => sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_).trans_eq ?_
  · rcases unit R (H:=H) (c,i) q with he|he <;> simp [he]
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,card_univ,count,starts_count hh,Nat.cast_pow]
  ring

theorem row (hh : H ≤ L) (ha : ∀ c : Site L, ((box H c R).card:ℝ) ≤ a)
    (x : Site L) :
    RowBound (packets (band (H:=H) R) x) (4*H^4*a/volume L) := by
  refine packet_rows _ (fun y => ?_) x
  rw [div_mul_cancel₀ _ (volume_pos L).ne']
  rw [←sum_subset (subset_univ (box H y.1 R)) (by
    intro q _ hq;rw [dead hq,abs_zero,zero_mul])]
  refine (sum_le_sum fun q _ => le_trans ?_ (overlap hh R q)).trans ?_
  · exact mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _)
      (by rcases unit R y q with he|he <;> simp [he])
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (ha _) (by positivity)

theorem normal (hh : H ≤ L) (he : ∀ q, 0 ≤ e q) (ψ : Wave (Site L))
    (R : Finset (Site L)) :
    ∑ y : Key L H, Lens.price ψ (band R y) e ≤ 4*H^4 * Lens.amount ψ R e := by
  unfold Lens.price Lens.amount
  rw [sum_comm,mul_sum,←sum_subset (subset_univ R) (by
    intro q _ hq
    have hx (c : Site L) : q ∉ box H c R := fun hh => hq (mem_filter.mp hh).1
    simp [band,hx])]
  refine sum_le_sum fun q _ => ?_
  rw [←mul_sum,←sum_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (overlap hh R q)) (mul_nonneg (he q) (sq_nonneg _))
  exact sum_le_sum fun y _ => by rcases unit R y q with h|h <;> simp [h]

theorem span (hc : ∀ p, ((C p).card:ℝ) ≤ B*H^2) (hA : 0 ≤ A)
    (hw : ∀ p, ∀ c ∈ C p, ∀ x y : Ix H, ∑ i, diff c x y (fun q => W p q i)^2 ≤ A) :
    Lens.span (coeff H C W) (4*H^4 * B * A) := by
  intro p
  rw [Fintype.sum_prod_type,←sum_subset (subset_univ (C p)) (by
    intro c _ h; simp [coeff,h])]
  refine (sum_le_sum fun c hc => sum_le_sum (g:=fun _ => A) fun i _ => ?_).trans ?_
  · simp only [coeff,ite_eq_left hc]
    exact hw p c hc i.1 i.2
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,card_univ,count]
  exact (mul_le_mul_of_nonneg_right (hc p) (by positivity)).trans_eq (by ring)

end Track
end Moat
