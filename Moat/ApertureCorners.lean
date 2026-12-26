module

public import Moat.ApertureCount

/-! # Projection onto the two tips in a transverse pairing
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Aperture
open Moat.Chords Moat.Side Moat.Across Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q z : Site L} {Z Y : Finset (Site L)} {d t r u v : ℝ}

open Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {f g : Site L → ℝ}

omit [NeZero L] in
theorem thin_tip (hd : 0 < d) (hd' : d ≤ 1/1000) (htd : t ≤ d)
    (hk : Thin t k) (hy : |s k.2| ≤ 2*d) :
    1-d ≤ c k.2 ∧ |c k.1| ≤ 2*d ∧ 1-d ≤ |s k.1| := by
  have h₀ := (cos_y (by linarith) hk).2.1
  have hc : 1-d ≤ c k.2 := by
    nlinarith only [h₀,pow_le_pow_left₀ (abs_nonneg _) hy 2,mul_le_mul_of_nonneg_left hd' hd.le]
  have h : |c k.1| ≤ 2*d := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hk.equation,hc,(abs_le.mp (c_range k.2)).2,htd,hd]
  refine ⟨hc,h,le_of_sq_le_sq ?_ (abs_nonneg _)⟩
  rw [sq_abs]
  have hm := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hm
  nlinarith only [cs k.1,hm,mul_le_mul_of_nonneg_left hd' hd.le,hd]

omit [NeZero L] in
theorem one_tip (hd : 0 < d) (hd' : d ≤ 1/1000) (htd : t ≤ d)
    (hk : Thin t k) (hy : |s k.2| ≤ 2*d) (hl : Thin t l) (hz : |s l.2| ≤ 2*d)
    (he : 0 ≤ s k.1 ↔ 0 ≤ s l.1) : gap k l ≤ 16*d := by
  obtain ⟨hc,ha,hx⟩ := thin_tip hd hd' htd hk hy
  obtain ⟨hc',ha',hx'⟩ := thin_tip hd hd' htd hl hz
  have h₁ : |s k.1-s l.1| ≤ d := by
    have hs := s_range k.1
    have ht := s_range l.1
    rw [abs_le]
    by_cases h : 0 ≤ s k.1
    · rw [abs_of_nonneg h] at hx hs
      rw [abs_of_nonneg (he.mp h)] at hx' ht
      constructor <;> linarith only [hs,ht,hx,hx']
    rw [abs_of_neg (lt_of_not_ge h)] at hx hs
    rw [abs_of_neg (lt_of_not_ge (mt he.mpr h))] at hx' ht
    constructor <;> linarith only [hs,ht,hx,hx']
  have h₂ : |c k.2-c l.2| ≤ d := by
    rw [abs_le]
    constructor <;> linarith only [hc,hc',(abs_le.mp (c_range k.2)).2,(abs_le.mp (c_range l.2)).2]
  unfold gap stepDist
  linarith only [ha,ha',hy,hz,abs_sub (c k.1) (c l.1),abs_sub (s k.2) (s l.2),h₁,h₂,hd]

def price (ψ : Wave (Site L)) (f g : Site L → ℝ) (d t : ℝ) :=
  √((55296*d*t*volume L+1024*Spectral.mass ψ g)*Spectral.mass ψ f)

theorem piece (hu : ‖ψ‖ = 1) (hs : Solo T)
    (hf : ∀ k, f k ≠ 0 → Thin t k ∧ |s k.2| ≤ 2*d) (hg : UnitMask g)
    (he : ∀ q, g q ≠ 0 → q ∈ shell L t)
    (ht : 0 < t) (htd : t ≤ d) (hd : d ≤ 1/1000) (hL : 1 ≤ t*L)
    (A : Finset (Site L)) (hA : ∀ k ∈ A, ∀ l ∈ A, 0 ≤ s k.1 ↔ 0 ≤ s l.1) :
    |P ψ T (cut A f) g| ≤ price ψ f g d t := by
  have hh := ht.trans_le htd
  have hx : ∃ l, ∀ k, cut A f k ≠ 0 → gap k l ≤ 16*d := by
    by_cases hs : ∃ l, cut A f l ≠ 0
    · obtain ⟨l,hl⟩ := hs
      refine ⟨l,fun k hk => ?_⟩
      simp only [cut,ne_eq,ite_eq_right_iff,not_forall] at hl hk
      exact one_tip hh hd htd (hf k hk.2).1 (hf k hk.2).2 (hf l hl.2).1 (hf l hl.2).2
        (hA k hk.1 l hl.1)
    exact ⟨0,fun k hk => (hs ⟨k,hk⟩).elim⟩
  obtain ⟨l,hl⟩ := hx
  have hl' := hL.trans (mul_le_mul_of_nonneg_right htd (Nat.cast_nonneg L))
  have hh' := restricted_test hu hs hl hg he ht (by linarith) (by linarith)
    (by linarith) hL (by linarith)
  have he' : Spectral.mass ψ (cut A f) ≤ Spectral.mass ψ f := by
    unfold Spectral.mass
    apply sum_le_sum
    intro k _
    rw [cut]
    split
    · exact le_rfl
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    positivity
  have hv := volume_pos L
  have hm := mass_nonneg ψ g
  rw [price,le_sqrt (abs_nonneg _)
    (mul_nonneg (by positivity) (mass_nonneg ..)),sq_abs]
  rw [show 55296*d*t*volume L=3456*(16*d)*t*volume L by ring]
  exact hh'.trans (mul_le_mul_of_nonneg_left he' (by positivity))

theorem corners (hu : ‖ψ‖ = 1) (hs : Solo T)
    (hf : ∀ k, f k ≠ 0 → Thin t k ∧ |s k.2| ≤ 2*d) (hg : UnitMask g)
    (he : ∀ q, g q ≠ 0 → q ∈ shell L t)
    (ht : 0 < t) (htd : t ≤ d) (hd : d ≤ 1/1000) (hL : 1 ≤ t*L) :
    |P ψ T f g| ≤ 2*price ψ f g d t := by
  let A := univ.filter (fun k : Site L => 0 ≤ s k.1)
  let B := univ.filter (fun k : Site L => ¬ 0 ≤ s k.1)
  have eh : cut A f + cut B f = f := by
    funext k
    by_cases hk : 0 ≤ s k.1 <;> simp [A,B,cut,hk]
  have hh := piece hu hs hf hg he ht htd hd hL
  have ha := hh A fun _ hk _ hl => iff_of_true (mem_filter.mp hk).2 (mem_filter.mp hl).2
  have hb := hh B fun _ hk _ hl => iff_of_false (mem_filter.mp hk).2 (mem_filter.mp hl).2
  have hz := P_add ψ T (cut A f) (cut B f) g
  rw [eh] at hz
  rw [hz,two_mul]
  exact (abs_add_le ..).trans (add_le_add ha hb)

end Aperture
end Moat
