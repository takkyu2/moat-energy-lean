module

public import Moat.Asymptotic
public import Moat.TubeTrial

/-! # Fourth roots of the density and its logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

structure Zone (x z : ℝ) : Prop where
  pos : 0 < x
  small : x^4 < 1
  one : 1 ≤ z
  value : z^4 = ell (x^4)
  spare : x*z^100 ≤ 1

theorem Zone.zpos (s : Zone x z) : 0 < z := zero_lt_one.trans_le s.one

theorem Zone.tiny (s : Zone x z) : x ≤ 1 :=
  (le_mul_of_one_le_right s.pos.le (one_le_pow₀ s.one)).trans s.spare

theorem Zone.use (s : Zone x z) {i : ℕ} (hi : i ≤ 100) : x*z^i ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.one hi) s.pos.le).trans s.spare

theorem Zone.square (s : Zone x z) {i : ℕ} (hi : i ≤ 100) : x^2*z^i ≤ 1 := by
  have := s.zpos
  exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one s.pos.le s.tiny (by decide : 2 ≠ 0))
    (by positivity)).trans (s.use hi)

theorem Zone.price (s : Zone x z) : diluteScale (x^4) = x^10/z^2 := by
  have hx := s.pos
  rw [diluteScale,← s.value,show z^4 = (z^2)^2 by ring,sqrt_sq (sq_nonneg z)]
  congr 1
  rw [← rpow_natCast_mul hx.le]
  norm_num

theorem spare_of_log (hx : 0 < x) (hz : 400 ≤ z) (he : z^4 = ell (x^4)) :
    x*z^100 ≤ 1 := by
  have hz' : 0 < z := by linarith
  rw [← log_le_log_iff (by positivity) one_pos,log_one,log_mul hx.ne' (by positivity),log_pow]
  rw [ell,one_div,log_inv,log_pow] at he
  have ha := mul_le_mul_of_nonneg_right hz hz'.le
  have hb : z^2 ≤ z^4 := pow_le_pow_right₀ (by linarith) (by decide)
  norm_num at he ⊢
  linarith only [ha,hb,he,log_le_sub_one_of_pos hz']

theorem transfer {P : ℝ → Prop} (h : ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → P (x^4)) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), P n := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  let a := max b 400
  filter_upwards [Dilute.small, tendsto_ell.eventually (eventually_ge_atTop (a^4))] with n hn he
  let x := √√n
  let z := √√(ell n)
  have hp := hn.1
  have hx : 0 < x := by unfold x; positivity
  have hq : x^4 = n := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hp.le]
  have hl : 0 < ell n := zero_lt_one.trans hn.2.2
  have hz : z^4 = ell (x^4) := by
    rw [hq,show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hl.le]
  have ha : a ≤ z := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (by unfold z; positivity) (by rw [hz,hq]; exact he)
  have hu : 400 ≤ z := (le_max_right _ _).trans ha
  rw [← hq]
  exact hb _ ((le_max_left _ _).trans ha) _ ⟨hx,hq.trans_lt hn.2.1,
    by linarith,hz,spare_of_log hx hu hz⟩

theorem eventually_price {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ z : ℝ in atTop, a ≤ b*z := by
  filter_upwards [eventually_ge_atTop (a/b)] with z hz
  exact (div_le_iff₀' hb).1 hz

theorem Zone.round (s : Zone x z) (i : ℕ) : ∃ m : ℕ, 0 < m ∧ z^i ≤ m*x^2 ∧ m*x^2 ≤ 2*z^i := by
  have hx := s.pos
  have hz := s.zpos
  have h : 1 ≤ z^i/x^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ hx.le s.tiny).trans (one_le_pow₀ s.one)
  refine ⟨⌈z^i/x^2⌉₊,Nat.ceil_pos.mpr (by positivity),
    (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _),?_⟩
  rw [← le_div_iff₀ (by positivity), mul_div_assoc]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ z^i/x^2 by positivity),h]

structure Layout (x z : ℝ) (R B : ℕ) : Prop extends Zone x z where
  block : 4 ∣ B
  ramp : 0 < R
  run : 2*R ≤ B
  low : z^10 ≤ R*x^2
  high : R*x^2 ≤ 2*z^10
  wide : z^20 ≤ B*x^2
  thin : B*x^2 ≤ 8*z^20

theorem layout (s : Zone x z) : ∃ R B, Layout x z R B := by
  obtain ⟨R,hr,hl,hh⟩ := s.round 10
  obtain ⟨D,_,hw,ht⟩ := s.round 20
  have hx := s.pos
  have hz := s.zpos
  refine ⟨R,4*D,s,dvd_mul_right _ _,hr,?_,hl,hh,?_,?_⟩
  · have h : 2*(R:ℝ) ≤ 4*D := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
      linarith only [hh,hw,pow_le_pow_right₀ s.one (by decide : 10 ≤ 20)]
    exact_mod_cast h
  · push_cast
    linarith only [hw,show 0 ≤ z^20 by positivity]
  · push_cast
    linarith only [ht]

end Ascent
end Moat
