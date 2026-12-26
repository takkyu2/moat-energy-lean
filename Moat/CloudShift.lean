module

public import Moat.CloudShield

/-! # The Fourier mass of a modulated field on the moat
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Cloud
open Moat.Chords Moat.Spectral Moat.Across Moat.Aperture Moat.Localized
variable {L : ℕ} [NeZero L] {Z Y : Finset (Site L)} {d t r a b : ℝ}
    {k l q z : Site L} {f g : Site L → ℝ}


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem modulation (z x k : Site L) (v : Site L → E) :
    fourier (fun y => (phase z x * conj (phase z y)) • v y) k =
      phase z x • fourier v (k+z) := by
  simp only [fourier,smul_sum,smul_smul,plane,phase_comm (k+z),phase_add,phase_comm _ k,
    phase_comm _ z,map_div₀,map_natCast,map_mul]
  refine sum_congr rfl fun _ _ => ?_
  congr 1
  ring

theorem brick_phase (Z : Finset (Site L)) (x y : Site L) :
    brick Z x y = (∑ z ∈ Z, phase z x * conj (phase z y)) / Z.card := by
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [brick,volume,Complex.ofReal_pow,Complex.ofReal_natCast,kernel,
    plane,map_div₀,map_natCast,mul_sum,sum_div]
  apply sum_congr rfl
  intro z _
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp

theorem spectrum (Z : Finset (Site L)) (x k : Site L) (v : Site L → E) :
    fourier (fun y => brick Z x y • v y) k =
    ((Z.card:ℂ)⁻¹) • ∑ z ∈ Z, phase z x • fourier v (k+z) := by
  simp_rw [←modulation _ x k v]
  simp only [fourier,brick_phase,div_eq_inv_mul,smul_sum,smul_smul,mul_sum,sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [mul_left_comm]

theorem spectrum_le (hz : 0 < (Z.card:ℝ)) (x k : Site L) (v : Site L → E) :
    ‖fourier (fun y => brick Z x y • v y) k‖^2 ≤
      (∑ z ∈ Z, ‖fourier v (k+z)‖^2)/Z.card := by
  rw [spectrum,norm_smul,norm_inv,Complex.norm_natCast,mul_pow]
  have he := norm_sum_le Z fun z => phase z x • fourier v (k+z)
  simp only [norm_smul,phase_norm,one_mul] at he
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (sq_nonneg _)).trans ?_
  have hc := sum_mul_sq_le_sq_mul_sq Z (fun _ => (1:ℝ))
    (fun z => ‖fourier v (k+z)‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  field_simp
  exact hc

theorem push_reindex (Z : Finset (Site L)) (g : Site L → ℝ) (k : Site L) :
    (∑ z ∈ Z, g (k+z)) = ∑ p, if p-k ∈ Z then g p else 0 := by
  rw [←sum_filter]
  refine sum_bij' (fun z _ => k+z) (fun p _ => p-k)
    (fun z h => mem_filter.mpr ⟨mem_univ _,by simpa using h⟩) (fun p h => (mem_filter.mp h).2)
    (fun _ _ => add_sub_cancel_left ..) (fun _ _ => add_sub_cancel ..) (fun _ _ => rfl)

theorem push_bound (hs : Z ⊆ disk L r) (ht : 0 < t) (htr : t ≤ r)
    (ht' : t ≤ 1/100) (hl : 1 ≤ t*L) (g : Site L → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ k ∈ shell L t, ∑ z ∈ Z, g (k+z) ≤ 96*r*t*volume L * ∑ p, g p := by
  simp_rw [push_reindex]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro p _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have he : (shell L t).filter (fun k => p-k ∈ Z) ⊆ window p (2*r) t := by
    intro k hk
    obtain ⟨hh,hn⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hh,?_⟩
    have ha := gap_shift (p-k) 0 k
    rw [sub_add_cancel,zero_add,gap_comm] at ha
    linarith only [ha,(mem_filter.mp (hs hn)).2]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card he)).trans ?_) (hg p)
  exact (window_count p ht ht' (by linarith : t ≤ 2*r) hl).trans_eq (by ring)

theorem shell_spectrum (hz : 0 < (Z.card:ℝ)) (hs : Z ⊆ disk L r)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (v : Site L → E) (x : Site L) :
    ∑ k ∈ shell L t, ‖fourier (fun y => brick Z x y • v y) k‖^2 ≤
      (96*r*t/frac Z)*∑ y, ‖v y‖^2 := by
  refine (sum_le_sum fun k _ => spectrum_le hz x k v).trans ?_
  rw [←sum_div]
  have he := push_bound hs ht htr ht' hl (fun p => ‖fourier v p‖^2) (fun p => sq_nonneg _)
  rw [parseval] at he
  refine (div_le_div_of_nonneg_right he hz.le).trans_eq ?_
  rw [frac]
  have hv := volume_pos L
  field_simp

theorem K_spectrum (hZ : Reflects Z) (hY : Reflects Y)
    (hz : 0 < (Z.card:ℝ)) (hs : Z ⊆ disk L r) (hc : frac Y ≤ a*frac Z)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (v : Site L → E) (hb : 0 ≤ b) (hv : ∀ y, ‖v y‖^2 ≤ b) (x : Site L) :
    ∑ k ∈ shell L t, ‖fourier (fun y => (K Z Y x y:ℂ) • v y) k‖^2 ≤
      96*r*t*a*b := by
  have hr := ht.trans_le htr
  have hh := frac_pos hz
  simp_rw [support_product hZ hY,mul_smul (brick Z x _)]
  refine (shell_spectrum hz hs ht htr ht' hl
    (fun y => (brick Z x y ^ 3 * kernel Y x y) • v y) x).trans ?_
  have he : ∑ y, ‖(brick Z x y ^ 3 * kernel Y x y) • v y‖^2 ≤ a*frac Z*b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((other_cost hz x Y).trans hc) hb)
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_left (hv y) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 96*r*t/frac Z)).trans_eq
    (by field_simp)

end Cloud
end Moat
