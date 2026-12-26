module

public import Moat.NearToll

/-! # Separating the parallel tips by the first component of the total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}


def width (p : ZMod L) := 1+c p+|s p|

omit [NeZero L] in
theorem support (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : t ≤ d^2)
    (hk : Thin t k) (hy : |s k.2| ≤ 2*d) : |c k.1| ≤ 9*d^2 := by
  have h₀ := (cos_y (by linarith only [ht,pow_le_pow_left₀ hd.le hd' 2]) hk).2.1
  rw [abs_le]
  constructor <;> linarith only [h₀,pow_le_pow_left₀ (abs_nonneg _) hy 2,ht,
    abs_le.mp hk.equation,(abs_le.mp (c_range k.2)).2,sq_nonneg d]

theorem sine_pair (p q : ZMod L) : |s (p+q)| ≤ |c p|+|c q| ∧ |s (p+q)| ≤ |s p|+|s q| := by
  rw [(trig_sum p q).2,add_comm (c p*s q)]
  suffices |s p*c q|+|c p*s q| ≤ |c p|+|c q| ∧ |s p*c q|+|c p*s q| ≤ |s p|+|s q| from
    ⟨(abs_add_le ..).trans this.1,(abs_add_le ..).trans this.2⟩
  rw [abs_mul,abs_mul]
  refine ⟨(add_le_add (mul_le_of_le_one_left (abs_nonneg _) (s_range _))
    (mul_le_of_le_one_right (abs_nonneg _) (s_range _))).trans_eq (add_comm ..),
    add_le_add (mul_le_of_le_one_right (abs_nonneg _) (c_range _))
    (mul_le_of_le_one_left (abs_nonneg _) (c_range _))⟩

omit [NeZero L] in
theorem roundoff (p : ZMod L) : 1-|c p| ≤ |s p| := by
  have h (x : ℝ) (hx : |x| ≤ 1) : x^2 ≤ |x| := by
    rw [←sq_abs,sq];exact mul_le_of_le_one_right (abs_nonneg _) hx
  linarith only [cs p,h _ (c_range p),h _ (s_range p)]

theorem alternatives (hd : 0 < d) (hd' : d ≤ 1/1000000000000) (ht : t ≤ d^2)
    (hk : Thin t k) (hy : |s k.2| ≤ 2*d) (hl : Thin t l) (hz : |s l.2| ≤ 2*d) :
    (width (k+l).1 ≤ 36*d^2 ∧ 1 ≤ gap (k+l) 0) ∨
    (1 ≤ width (k+l).1 ∧ gap (k+l) 0 ≤ 16*d) := by
  have hs : |s (k+l).1| ≤ 18*d^2 := (sine_pair k.1 l.1).1.trans (by
    linarith only [support hd (by linarith) ht hk hy,support hd (by linarith) ht hl hz])
  have ha := roundoff (k+l).1
  unfold width gap
  rw [Prod.fst_zero,Prod.snd_zero,base_step,base_step]
  rcases le_total (c (k+l).1) 0 with he|he
  · rw [abs_of_nonpos he] at ha
    exact Or.inl ⟨by linarith,by linarith only [he,(abs_le.mp (c_range (k+l).2)).2, abs_nonneg (s (k+l).1),abs_nonneg (s (k+l).2)]⟩
  rw [abs_of_nonneg he] at ha
  have ht' : t ≤ d := ht.trans (by nlinarith)
  have h₁ := (thin_tip hd (by linarith) ht' hk hy).1
  have h₂ := (thin_tip hd (by linarith) ht' hl hz).1
  have h₃ : |s k.2*s l.2| ≤ (2*d)*(2*d) := by
    rw [abs_mul];exact mul_le_mul hy hz (abs_nonneg _) (by positivity)
  refine Or.inr ⟨by linarith [abs_nonneg (s (k+l).1)],?_⟩
  change _ + (1-c (k.2+l.2)+|s (k.2+l.2)|) ≤ _
  rw [c_sum]
  linarith only [hy,hz,(sine_pair k.2 l.2).2,abs_le.mp h₃,ha,hs,
    mul_le_mul h₁ h₂ (by linarith) (by linarith),mul_le_mul_of_nonneg_left hd' hd.le,hd]

theorem localize_tip (hp : width (k+l).1 ≤ 100*d^2) (hk : Thin t k) (hl : Thin t l)
    (hd : 0 < d) (ht : 0 < t) : |s k.2| ≤ 32*(d+√t) := by
  have hu : |c k.1+c l.1| ≤ 100*d^2 := by
    unfold width at hp
    change 1+c (k.1+l.1)+|s (k.1+l.1)| ≤ _ at hp
    rw [(decode k.1 l.1).1,show c k.1+_ = (1+c (k.1+l.1))*c k.1+s (k.1+l.1)*s k.1 by ring]
    have hm : |s (k.1+l.1)*s k.1| ≤ |s (k.1+l.1)| := by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (s_range _)
    refine (abs_add_le ..).trans ((add_le_add (abs_factor ..) hm).trans ?_)
    rw [abs_of_nonneg (by linarith [(abs_le.mp (c_range (k.1+l.1))).1] : 0 ≤ 1+c (k.1+l.1))]
    exact hp
  have hy : 1-c k.2 ≤ 100*d^2+2*t := by
    linarith only [abs_le.mp hu,abs_le.mp hk.equation,abs_le.mp hl.equation,
      (abs_le.mp (c_range l.2)).2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hy,cs k.2,sq_nonneg (1-c k.2),sq_sqrt ht.le,ht,sq_nonneg d,
    mul_nonneg hd.le (sqrt_nonneg t)]

end Seam
end Moat
