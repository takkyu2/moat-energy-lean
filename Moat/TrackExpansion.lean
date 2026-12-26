module

public import Moat.TrackGrid

/-! # Tensor expansion of a multiplier in the second frequency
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

def coeff (H : ℕ) (C : Site L → Finset (Site L)) (W : Site L → Site L → I → ℝ)
    (p : Site L) (y : Key L H) (i : I) :=
  if y.1 ∈ C p then diff y.1 y.2.1 y.2.2 (fun q => W p q i) else 0

def mask (W : Site L → Site L → I → ℝ) : VectorMask L Unit I :=
  fun _ i k q => W (k+q) q i

def Reads (H : ℕ) (C : Site L → Finset (Site L)) (Z S R : Finset (Site L))
    (W : Site L → Site L → I → ℝ) :=
  ∀ k ∈ S, ∀ q ∈ R, ∀ z ∈ Z, ∀ i, W (k+q+z) q i ≠ 0 →
    starts H q ⊆ C (k+q+z)

omit [Fintype I] in
theorem factor (hh : H ≤ L) (hq : q ∈ R) (i : I) (he : W p q i ≠ 0 → starts H q ⊆ C p) :
    (∑ y : Key L H, band R y q * coeff H C W p y i) = H^4 * W p q i := by
  rw [Fintype.sum_prod_type]
  rw [←sum_subset (subset_univ (starts H q)) (by
    intro c _ hc
    have hu : q ∉ box H c R := fun h => hc (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    simp [band,hu])]
  have ht (c : Site L) (hc : c ∈ starts H q) :
      ∑ x : Ix H × Ix H, band R (c,x) q * coeff H C W p (c,x) i =
        (H:ℝ)^2 * W p q i := by
    by_cases ha : c ∈ C p
    · rw [Fintype.sum_prod_type]
      simp only [coeff,ite_eq_left ha]
      exact diff_sum (mem_filter.mpr ⟨hq,(mem_filter.mp hc).2⟩) (fun q => W p q i)
    have hz : W p q i = 0 := not_ne_iff.mp (fun hx => ha (he hx hc))
    simp [coeff,ha,hz]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,starts_count hh,Nat.cast_pow]
  ring

omit [Fintype I] in
theorem blurred (hh : H ≤ L) (hr : Reads H C Z S R W) (hk : k ∈ S)
    (hq : q ∈ R) (i : I) :
    (∑ y : Key L H, band R y q * Lens.blur Z (coeff H C W) (k+q) y i) =
      H^4 * smear Z (mask W) () i k q := by
  simp only [Lens.blur,smear_value,mul_div_assoc',mul_sum,←sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [mask,add_right_comm k z q]
  exact factor hh hq i (hr k hk q hq z hz i)

theorem exact_line (hh : H ≤ L) (hr : Reads H C Z S R W)
    (T : Family L Unit I) (ψ : Wave (Site L)) :
    line (Lens.acted (Lens.blur Z (coeff H C W)) T) ψ (Lens.one S) (band R) =
      H^4 * rect (bundle ψ T (smear Z (mask W))) S R := by
  simp only [line,bill,rank,Lens.one,cut,ite_mul,one_mul,zero_mul,Lens.acted_atom,
    rect,bundle,Fintype.sum_unique,mul_sum]
  rw [sum_comm]
  rw [←sum_subset (subset_univ S) (by intro k _ hk; simp [hk])]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  rw [←sum_subset (subset_univ R) (by
    intro q _ hq
    have hx (c : Site L) : q ∉ box H c R := fun h => hq (mem_filter.mp h).1
    simp [band,hx])]
  refine sum_congr rfl fun q hq => ?_
  simp only [ite_eq_left hk]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp only [←mul_assoc,←sum_mul,blurred hh hr hk hq]

end Track
end Moat
