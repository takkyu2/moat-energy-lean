module

public import Moat.Transfer
public import Moat.Counting

/-! # Fourier windows in the two-color transfer inequality
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

def packet (f : Site L → ℝ) (x y : Site L) :=
  ∑ k, (f k : ℂ) * plane k x * conj (plane k y)

def packets (f : I → Site L → ℝ) (x : Site L) (i : I) : Site L → ℂ := packet (f i) x

def mass (ψ : Wave (Site L)) (f : Site L → ℝ) := ∑ k, (f k)^2 * ‖mode k ψ‖^2
def area (f : Site L → ℝ) := ∑ k, (f k)^2
def occ (ψ : Wave (Site L)) (S : Finset (Site L)) := ∑ k ∈ S, ‖mode k ψ‖^2

theorem packet_apply (f : Site L → ℝ) (x : Site L) (ψ : Wave (Site L)) :
    lower (packet f x) ψ = ∑ k, ((f k : ℂ) * plane k x) • mode k ψ := by
  simp only [lower_apply,packet,mode_apply,fourier,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]

theorem packet_mass (f : Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ x, ‖lower (packet f x) ψ‖^2 = mass ψ f := by
  have he := synth_parseval (fun k => (f k : ℂ) • mode k ψ)
  simp only [synth,smul_smul,mul_comm (plane _ _),norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  simp only [packet_apply]
  exact he

theorem packet_D (ψ : Wave (Site L)) (f : I → Site L → ℝ) :
    D ψ (packets f) = ∑ i, mass ψ (f i) := by
  rw [D,sum_comm]
  exact sum_congr rfl fun i _ => packet_mass _ _

theorem packet_overlap (f g : Site L → ℝ) (x : Site L) :
    overlap (packet f x) (packet g x) =
      ∑ k, ((f k : ℂ) * plane k x) * conj ((g k : ℂ) * plane k x) := by
  unfold overlap packet
  simp only [map_sum,mul_sum,sum_mul,map_mul,starRingEnd_self_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp_rw [show ∀ k y, (f k : ℂ) * plane k x * conj (plane k y) *
    (conj (g j : ℂ) * conj (plane j x) * plane j y) =
    ((f k : ℂ) * plane k x * (conj (g j : ℂ) * conj (plane j x))) *
    (plane j y * conj (plane k y)) by intros;ring,←mul_sum,plane_orth']
  simp

theorem packet_overlap_le (f g : Site L → ℝ) (x : Site L) :
    ‖overlap (packet f x) (packet g x)‖ ≤ (∑ k, |f k| * |g k|)/volume L := by
  rw [packet_overlap,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,plane_norm,volume]
  exact le_of_eq (by ring)

theorem packet_weight (f : Site L → ℝ) (x : Site L) :
    weight (packet f x) ≤ area f / volume L := by
  simpa only [overlap_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _),
    ←sq,sq_abs,area] using packet_overlap_le f f x

theorem packet_rows (f : I → Site L → ℝ) {a : ℝ}
    (ha : ∀ i, ∑ k, |f i k| * ∑ j, |f j k| ≤ a * volume L)
    (x : Site L) : RowBound (packets f x) a := by
  intro i
  refine (sum_le_sum (fun j _ => packet_overlap_le (f i) (f j) x)).trans ?_
  rw [←sum_div,div_le_iff₀ (volume_pos L),sum_comm]
  simp_rw [←mul_sum]
  exact ha _

theorem area_nonneg (f : Site L → ℝ) : 0 ≤ area f := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_nonneg (ψ : Wave (Site L)) (f : Site L → ℝ) : 0 ≤ mass ψ f :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem occ_nonneg (ψ : Wave (Site L)) (S : Finset (Site L)) : 0 ≤ occ ψ S :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem occ_mono (ψ : Wave (Site L)) {S T : Finset (Site L)} (h : S ⊆ T) :
    occ ψ S ≤ occ ψ T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem occ_le {N : ℕ} {u : Repulsion} {ψ : Wave (Site L)}
    (h : State u N ψ) (S : Finset (Site L)) : occ ψ S ≤ N :=
  (occ_mono ψ (subset_univ S)).trans_eq (mode_mass h)

theorem occ_tail (ψ : Wave (Site L)) {s : ℝ} (hs : 0 < s) {S : Finset (Site L)}
    (h : ∀ k ∈ S, k ∉ shell L s) : occ ψ S ≤ kinetic ψ / s^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [occ,band_mass] using shell_tail hs h ψ

theorem bounded_sum {X : Type} [Fintype X] (f : X → ℝ) {S : Finset X} {a : ℝ}
    (hz : ∀ k, k ∉ S → f k = 0) (hb : ∀ k, f k ≤ a) :
    ∑ k, f k ≤ a * S.card := by
  rw [←sum_subset (subset_univ S) (fun k _ h => hz k h)]
  simpa only [sum_const,nsmul_eq_mul,mul_comm a] using
    (sum_le_sum (s := S) fun k _ => hb k)

theorem area_bound (f : Site L → ℝ) {S : Finset (Site L)} {a : ℝ}
    (hz : ∀ k, k ∉ S → f k = 0) (hb : ∀ k, |f k| ≤ a) :
    area f ≤ a^2 * S.card := by
  refine bounded_sum _ (fun k h => by simp [hz k h]) fun k => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb k) 2

theorem sum_mass (ψ : Wave (Site L)) (f : I → Site L → ℝ) :
    ∑ i, mass ψ (f i) = ∑ k, (∑ i, (f i k)^2)*‖mode k ψ‖^2 := by
  simp only [mass,sum_mul]
  rw [sum_comm]

theorem sum_mass_le (ψ : Wave (Site L)) (f : I → Site L → ℝ) {S : Finset (Site L)} {A : ℝ}
    (hz : ∀ i k, k ∉ S → f i k = 0) (hb : ∀ k, ∑ i, (f i k)^2 ≤ A) :
    ∑ i, mass ψ (f i) ≤ A * occ ψ S := by
  rw [sum_mass,←sum_subset (subset_univ S) (by
    intro k _ hk
    simp only [fun i => hz i k hk,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_mul]),
    occ,mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hb k) (sq_nonneg _)

theorem mass_bound (ψ : Wave (Site L)) (f : Site L → ℝ) {S : Finset (Site L)} {a : ℝ}
    (hz : ∀ k, k ∉ S → f k = 0) (hb : ∀ k, |f k| ≤ a) :
    mass ψ f ≤ a^2 * occ ψ S := by
  simpa using sum_mass_le ψ (fun _ : Unit => f) (S := S) (A := a^2) (fun _ => hz)
    (fun k => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb k) 2)

theorem sum_mass_ge (ψ : Wave (Site L)) (f : I → Site L → ℝ) {S : Finset (Site L)} {A : ℝ}
    (ha : ∀ k ∈ S, A ≤ ∑ i, (f i k)^2) :
    A * occ ψ S ≤ ∑ i, mass ψ (f i) := by
  rw [sum_mass,occ,mul_sum]
  exact (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (ha k hk)
    (sq_nonneg _)).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun _ _ _ => mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

end Spectral
end Moat
