module

public import Moat.ShapeNorm
public import Moat.Strip

/-! # Plane wave packets and discrete derivatives on the torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def signal (S : Finset (Site L)) (w : Site L → ℂ) (x : Site L) :=
  (∑ k ∈ S, conj (phase k x) * w k) / (S.card : ℂ)

def realPart (f : Site L → ℂ) (x : Site L) : ℂ := (f x).re

def packet (S : Finset (Site L)) := realPart (signal S (fun _ => 1))

def delta (d : Site L) (f : Site L → ℂ) (x : Site L) := f (x+d) - f x

variable {S : Finset (Site L)} {w : Site L → ℂ} {a A : ℝ}

theorem signal_norm (hS : 0 < S.card) (hw : ∀ k ∈ S, ‖w k‖ ≤ a) (x : Site L) :
    ‖signal S w x‖ ≤ a := by
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hS
  rw [signal,norm_div,Complex.norm_natCast,div_le_iff₀ hp,mul_comm a]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := S) fun k hk => hw k hk

theorem signal_fourier (S : Finset (Site L)) (w : Site L → ℂ) :
    signal S w = ((L : ℂ) / S.card) • fourier (fun k => if k ∈ S then w k else 0) := by
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  funext x
  rw [signal,Pi.smul_apply,fourier,smul_eq_mul,mul_sum,sum_div]
  simp only [smul_eq_mul,mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun k _ => ?_
  rw [plane_comm,plane,map_div₀,map_natCast]
  field_simp

theorem signal_rms (hS : 0 < S.card) (hw : ∀ k ∈ S, ‖w k‖ ≤ a)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hL : (L : ℝ)^2 ≤ A^2 * S.card) :
    rms (signal S w) ≤ A * a := by
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hS
  let f (k : Site L) := if k ∈ S then w k else 0
  have he : rms (fourier f) ^ 2 ≤ (S.card : ℝ) * a^2 := by
    rw [rms_sq,weight,parseval]
    simp only [f,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
      ←sum_filter,filter_mem_eq_inter,univ_inter]
    simpa using sum_le_sum (s := S) (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hw k hk) 2)
  rw [signal_fourier,rms_smul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,mul_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul hL he (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem stencil_phase (k x : Site L) :
    stencil (fun y => conj (phase k y)) x = conj (phase k x) * g (momentum k) := by
  simp only [stencil,sub_eq_add_neg,phase_add,phase_neg,map_mul,starRingEnd_self_apply,
    smul_eq_mul,←phase_symbol]
  ring

theorem signal_stencil (S : Finset (Site L)) (w : Site L → ℂ) :
    stencil (signal S w) = signal S (fun k => (g (momentum k) : ℂ) * w k) := by
  funext x
  simp only [stencil,signal,smul_eq_mul,←add_div,←mul_div_assoc,←sub_div,←sum_add_distrib,
    mul_sum,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_assoc,←stencil_phase,stencil,smul_eq_mul]
  ring

theorem signal_delta (S : Finset (Site L)) (w : Site L → ℂ) (d : Site L) :
    delta d (signal S w) = signal S (fun k => (conj (phase k d) - 1) * w k) := by
  funext x
  simp only [delta,signal,phase_add,map_mul,←sub_div,←sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by ring

omit [NeZero L] in
theorem norm_realPart (f : Site L → ℂ) (x : Site L) : ‖realPart f x‖ ≤ ‖f x‖ := by
  rw [realPart,Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem rms_realPart (f : Site L → ℂ) : rms (realPart f) ≤ rms f :=
  rms_mono (norm_realPart f)

omit [NeZero L] in
theorem stencil_realPart (f : Site L → ℂ) : stencil (realPart f) = realPart (stencil f) := by
  funext x
  simp [realPart,stencil,smul_eq_mul,div_eq_mul_inv]

omit [NeZero L] in
theorem delta_realPart (d : Site L) (f : Site L → ℂ) :
    delta d (realPart f) = realPart (delta d f) := by
  funext x
  simp [delta,realPart]

theorem packet_norm (hS : 0 < S.card) (x : Site L) : ‖packet S x‖ ≤ 1 :=
  (norm_realPart _ _).trans (signal_norm hS (fun _ _ => norm_one.le) x)

theorem packet_rms (hS : 0 < S.card) (hA : 0 ≤ A) (hL : (L : ℝ)^2 ≤ A^2 * S.card) :
    rms (packet S) ≤ A := by
  exact (rms_realPart _).trans ((signal_rms hS (fun _ _ => norm_one.le)
    zero_le_one hA hL).trans_eq (mul_one _))

theorem packet_stencil (hS : 0 < S.card) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hL : (L : ℝ)^2 ≤ A^2 * S.card) (hg : ∀ k ∈ S, |g (momentum k)| ≤ a) :
    rms (stencil (packet S)) ≤ A*a := by
  rw [packet,stencil_realPart,signal_stencil]
  exact (rms_realPart _).trans (signal_rms hS
    (fun k hk => by simpa using hg k hk) ha hA hL)

theorem packet_delta (hS : 0 < S.card) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hL : (L : ℝ)^2 ≤ A^2 * S.card) {d : Site L}
    (hg : ∀ k ∈ S, ‖phase k d - 1‖ ≤ a) :
    rms (delta d (packet S)) ≤ A*a ∧ ∀ x, ‖delta d (packet S) x‖ ≤ a := by
  rw [packet,delta_realPart,signal_delta]
  have hh : ∀ k ∈ S, ‖(conj (phase k d) - 1) * (1:ℂ)‖ ≤ a := by
    intro k hk
    rw [mul_one,show conj (phase k d) - 1 = conj (phase k d - 1) by simp,Complex.norm_conj]
    exact hg _ hk
  exact ⟨(rms_realPart _).trans (signal_rms hS hh ha hA hL),
    fun x => (norm_realPart _ _).trans (signal_norm hS hh x)⟩

theorem packet_eq (S : Finset (Site L)) (x : Site L) :
    packet S x = (((∑ k ∈ S, (phase k x).re) / (S.card : ℝ) : ℝ) : ℂ) := by
  rw [packet,realPart,signal,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  simp [Complex.re_sum]

theorem packet_neg (S : Finset (Site L)) (x : Site L) : packet S (-x) = packet S x := by
  simp [packet_eq]

theorem packet_ex (hS : 0 < S.card) (hp : ∀ k ∈ S, 7/8 ≤ (phase k (ex L)).re) :
    ∃ x : ℝ, 7/8 ≤ x ∧ packet S (ex L) = x := by
  rw [packet_eq]
  refine ⟨_,?_,rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hS : 0 < (S.card : ℝ)),mul_comm]
  simpa using sum_le_sum hp

end HC
end Moat
