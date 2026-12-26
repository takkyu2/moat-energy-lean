module

public import Moat.RelayTest
public import Moat.GlideSequence

/-! # The forward commutator uses only a single packet, of area O(rt)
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


theorem cap (ψ : Wave (Site L)) (S : Finset (Site L)) (g : Site L → ℝ)
    (he : ∀ k ∈ S, |g k| ≤ a) :
    Spectral.mass ψ (cut S g) ≤ a^2*occ ψ S := by
  have hh := sum_mass_le (I:=Unit) (A:=a^2) ψ (fun _ => cut S g) (S:=S)
    (fun _ _ hk => by simp [cut,hk]) (fun k => by
      simp only [Fintype.sum_unique,cut]
      split
      · rename_i hk
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he k hk) 2
      simpa using sq_nonneg a)
  simpa using hh

theorem front_cap (hz : Frame r Z) (ψ : Wave (Site L)) (S : Finset (Site L))
    (hg : UnitMask g) :
    ∑ i, Spectral.mass ψ (cut S (Screen.front Z g i)) ≤ occ ψ S := by
  refine le_trans (sum_mass_le ψ _ (S:=S) (A:=1) (fun _ _ hk => by simp [cut,hk]) ?_) (one_mul _).le
  intro k
  by_cases hk : k ∈ S
  · simp only [cut,ite_eq_left hk]
    exact (Screen.front_sq hz.admissible g k).trans
      ((pow_le_pow_left₀ (hg k).1 (hg k).2 2).trans_eq (one_pow _))
  simp [cut,hk]

theorem front_row (hz : Frame r Z) (hg : UnitMask g)
    (R : Finset (Site L)) (i k : Site L) :
    |cut R (Screen.front Z g i) k| * ∑ j, |cut R (Screen.front Z g j) k| ≤ 1 := by
  by_cases hk : k ∈ R
  · have he (j : Site L) : |cut R (Screen.front Z g j) k| ≤
        Pane.kernel Z (k-j)/√(Z.card:ℝ) := by
      have h₀ : 0 ≤ Pane.kernel Z (k-j) := (soften_unit _ (base_unit _) 3 _).1
      rw [cut,ite_eq_left hk,Screen.front,←Pane.kernel,abs_of_nonneg
        (div_nonneg (mul_nonneg h₀ (hg k).1) (sqrt_nonneg _))]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h₀ (hg k).2) (sqrt_nonneg _)
    have h₁ := (he i).trans (div_le_div_of_nonneg_right
      (show Pane.kernel Z (k-i) ≤ 1 from (soften_unit _ (base_unit _) 3 _).2) (sqrt_nonneg _))
    refine (mul_le_mul h₁ (sum_le_sum fun j _ => he j) (sum_nonneg fun j _ => abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [←sum_div,show ∑ i, Pane.kernel Z (k-i) = (Z.card:ℝ) from
      ((Equiv.subLeft k).sum_comp (Pane.kernel Z)).trans (Screen.soft_total hz.pos 3),
      div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),one_mul,div_self hz.pos.ne']
  simp [cut,hk]

theorem front_rows (hz : Frame r Z) (hg : UnitMask g) (hr : R ⊆ shell L t)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r) (hL : 1 ≤ t*L)
    (x : Site L) :
    RowBound (packets (fun i => cut R (Screen.front Z g i)) x) (672*r*t) := by
  apply packet_rows
  intro i
  rw [←sum_subset (subset_univ (window i (14*r) t)) (by
    intro k _ hn
    have he : cut R (Screen.front Z g i) k = 0 := by
      by_cases hk : k ∈ R
      · have hp : Pane.kernel Z (k-i) = 0 := not_ne_iff.mp
          fun h => hn (mem_filter.mpr ⟨hr hk,hz.live h⟩)
        rw [cut,ite_eq_left hk,Screen.front,←Pane.kernel,hp,zero_mul,zero_div]
      simp [cut,hk]
    rw [he,abs_zero,zero_mul])]
  refine (sum_le_sum (fun k _ => front_row hz hg R i k)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (window_count i ht ht' (by linarith : t ≤ 14*r) hL).trans_eq (by ring)

theorem near_leg (hu : ‖ψ‖ = 1) {T : Family L Unit (Site L)} (hm : Free T)
    (hz : Frame r Z) (hg : UnitMask g) (hr : R ⊆ shell L t)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r) (hL : 1 ≤ t*L)
    (l : Site L → ℝ) :
    (line T ψ l (fun i => cut R (Screen.front Z g i)))^2 ≤
      Spectral.mass ψ l * (2*(672*r*t)*volume L + occ ψ R) := by
  have := hz.1
  have he := hm.probe_le hu (fun _ => l) _ (by positivity : 0 ≤ 672*r*t)
    (front_rows hz hg hr ht ht' htr hL)
  simp only [Fintype.sum_unique] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (front_cap hz ψ R hg))
    (mass_nonneg ..))

end Relay
end Moat
