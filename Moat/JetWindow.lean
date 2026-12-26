module

public import Moat.JetTaylor

/-! # A separable first-order correction to the measured pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


def weight (r τ t δ : ℝ) := δ*t/(r*τ)

def term (Z : Finset (Site L)) (f m : Site L → ℝ) (k q i : Site L) :=
  f k*m q * pull k q * dy Z (q-i)

def patched (Z : Finset (Site L)) (f m : Site L → ℝ) (k q i : Site L) :=
  datumAt Z f m i k q + (term Z f m k q i+term Z f m q k i)

omit [NeZero L] in
theorem patched_flip (Z : Finset (Site L)) (f m : Site L → ℝ) (k q i : Site L) :
    patched Z f m k q i = patched Z f m q k i := by
  rw [patched,patched,datum_flip,add_comm (term ..)]

structure Window (r d τ : ℝ) (Z : Finset (Site L)) (f m : Site L → ℝ) : Prop
    extends Sector r τ Z f m where
  square : r^2 ≤ d^3
  left : Tame d f
  right : Tame d m
  axis : ∀ k, f k ≠ 0 → |s k.2| ≤ 2*d
  other : ∀ q, m q ≠ 0 → τ ≤ |s q.2| ∧ |s q.2| ≤ 16*τ

omit [NeZero L] in
theorem Scale.weight_pos (hs : Scale L h t r d τ δ) : 0 < Jet.weight r τ t δ :=
  div_pos (mul_pos hs.err hs.tpos) (mul_pos hs.rpos hs.tau)

omit [NeZero L] in
theorem Scale.horizontal (hs : Scale L h t r d τ δ) :
    t/r ≤ Jet.weight r τ t δ := by
  have ht := hs.tpos
  have hτ := hs.tau
  have hr := hs.rpos
  rw [Jet.weight]
  field_simp
  exact hs.angle

omit [NeZero L] in
theorem Scale.vertical (hs : Scale L h t r d τ δ) :
    (t/τ/r)^2 ≤ Jet.weight r τ t δ := by
  have ht := hs.tpos
  have hτ := hs.tau
  have hr := hs.rpos
  rw [Jet.weight]
  field_simp
  linarith only [hs.rate]

omit [NeZero L] in
theorem Scale.angular (hs : Scale L h t r d τ δ) (he : r ≤ d^2) :
    t/τ/d ≤ Jet.weight r τ t δ := by
  have ht := hs.tpos
  have hτ := hs.tau
  have hr := hs.rpos
  have hd := hs.dpos
  rw [Jet.weight]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left (hs.ratio.trans hs.angle) hd.le]

/- The angular error only requires the cell width to be at most δ d.
The two angle inequalities already imply d ≤ δ². -/
omit [NeZero L] in
theorem Scale.angular_wide (hs : Scale L h t r d τ δ) (he : r^2 ≤ d^3) :
    t/τ/d ≤ Jet.weight r τ t δ := by
  have ht := hs.tpos
  have hτ := hs.tau
  have hr := hs.rpos
  have hd := hs.dpos
  have he₀ := hτ.trans_le hs.angle
  have hd₀ : d ≤ δ^2 := by
    rw [sq]
    exact hs.side.trans (mul_le_mul_of_nonneg_left hs.angle he₀.le)
  have hr₀ : r ≤ δ*d := le_of_sq_le_sq (he.trans (by
    rw [mul_pow,pow_succ d 2,mul_comm (d^2)]
    exact mul_le_mul_of_nonneg_right hd₀ (sq_nonneg _))) (by positivity)
  rw [Jet.weight]
  field_simp
  linarith only [hr₀]

theorem Correction.kernel (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) (hy : Frame r Z) (i : Site L) :
    |Pane.kernel Z (q-z-i)-Pane.kernel Z (q-i) - pull k q*dy Z (q-i)| ≤
      10^7 * Jet.weight r τ t δ := by
  have hτ := hs.tau
  have hr := hs.rpos
  have ht := hs.tpos
  obtain ⟨hu,hv⟩ := hz.small hc hτ
  have he := kernel_taylor (z:= -z) hy hz.hx.neg hz.hy.neg (q-i)
  rw [show q-i+-z = q-z-i by abel,abs_neg,neg_div,neg_sq] at he
  have ha : 2048*|u|/r ≤ 4096*Jet.weight r τ t δ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) hr.le).trans
      ((by ring : 2048*(2*t)/r=4096*(t/r)).trans_le
        (mul_le_mul_of_nonneg_left hs.horizontal (by norm_num)))
  have hb : (v/r)^2 ≤ 64*Jet.weight r τ t δ := by
    rw [←sq_abs,abs_div,abs_of_pos hr]
    refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hv hr.le) 2).trans ?_
    rw [mul_div_assoc,mul_pow]
    linarith only [hs.vertical]
  have hd : |(v+pull k q)*dy Z (q-i)| ≤ 1024*Jet.weight r τ t δ := by
    rw [abs_mul]
    refine (mul_le_mul (hz.ey.trans hs.round) (dy_size hy (q-i)) (abs_nonneg (dy Z (q-i)))
      (by have := hs.err;positivity)).trans ?_
    have := hs.err
    rw [Jet.weight]
    field_simp
    linarith only [hs.top]
  simp only [abs_le] at he hd ⊢
  constructor <;> linarith only [he.1,he.2,hd.1,hd.2,ha,hb,hs.weight_pos]

theorem Correction.gaps (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) :
    gap (k+z) k ≤ 40*(t/τ) ∧ gap (q-z) q ≤ 40*(t/τ) := by
  obtain ⟨hu,hv⟩ := hz.small hc hs.tau
  have ht : t ≤ t/τ :=
    (le_div_iff₀ hs.tau).mpr (mul_le_of_le_one_right hs.tpos.le hs.top)
  have hx := hz.hx.neg.step q.1
  have hy := hz.hy.neg.step q.2
  rw [abs_neg] at hx hy
  rw [sub_eq_add_neg]
  refine ⟨(add_le_add (hz.hx.step k.1) (hz.hy.step k.2)).trans ?_,
    (add_le_add hx hy).trans ?_⟩ <;> linarith

theorem Correction.mask (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) (hw : Window r d τ Z f m) :
    |f (k+z)*m (q-z)-f k*m q| ≤ 800*Jet.weight r τ t δ := by
  have hd := hs.dpos
  have he := hs.angular_wide hw.square
  have h₀ {p l : Site L} {M : Site L → ℝ} (hm : Tame d M) (hh : gap p l ≤ 40*(t/τ)) :
      |M p-M l| ≤ 400*Jet.weight r τ t δ := by
    refine (hm.2.2 ..).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hd.le).trans
      ((by ring : 10*(40*(t/τ))/d=400*(t/τ/d)).trans_le
        (mul_le_mul_of_nonneg_left he (by norm_num)))
  rw [show f (k+z)*m (q-z)-f k*m q =
    (f (k+z)-f k)*m (q-z) + f k*(m (q-z)-m q) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hg := hz.gaps hs hc
  exact (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (hw.right.bound _)).trans (h₀ hw.left hg.1))
    ((mul_le_of_le_one_left (abs_nonneg _) (hw.left.bound _)).trans (h₀ hw.right hg.2))).trans_eq
      (by ring)

theorem Window.zero (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hq : τ/4 ≤ |s q.2|) : f q = 0 := by
  have hv := mul_le_mul_of_nonneg_right hs.small hs.tau.le
  by_contra he
  linarith only [hv,hs.side,hq,hw.axis q he,hs.tau]

theorem Correction.data (hz : Correction k q z u v) (hs : Scale L h t r d τ δ)
    (hc : Chart d τ t k q) (hw : Window r d τ Z f m) (i : Site L) :
    |datumAt Z f m i (k+z) (q-z)-patched Z f m k q i| ≤
      10^8 * Jet.weight r τ t δ := by
  have hm := hz.mask hs hc hw
  have ht := hz.kernel hs hc hw.window i
  have hh : τ/4 ≤ |s (q-z).2| := by
    have h₁ := abs_le.mp ((abs_abs_sub_abs_le ..).trans
      ((sine_gap (q-z) q).trans (hz.gaps hs hc).2))
    linarith only [h₁.1,hc.2.2.2.1,hs.dx,hs.le,hs.side,hs.tau,
      mul_le_mul_of_nonneg_right hs.small hs.tau.le]
  rw [patched,unfold_datum,unfold_datum,term,term,hw.zero hs hh,
    hw.zero hs (show τ/4 ≤ |s q.2| by linarith only [hc.2.2.2.1,hs.tau])]
  have hv : |f k*m q| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw.right.bound _)).trans (hw.left.bound _)
  have h₁ := mul_le_mul hm (limits Z (q-z-i)) (abs_nonneg _) (by
    have := hs.weight_pos; positivity)
  have h₂ := mul_le_mul hv ht (abs_nonneg _) zero_le_one
  rw [←abs_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,hs.weight_pos]

theorem matched (hs : Scale L h t r d τ δ) (hc : Chart d τ t k q)
    (hw : Window r d τ Z f m) (i : Site L) :
    |patched Z f m k q i - liftedRaw Z f m r τ (k+q) i| ≤
      10^34 * Jet.weight r τ t δ := by
  obtain ⟨z,u,v,hz,he,hρ⟩ := project hs hc
  have h₁ := (hw.toSector.consistent i).error hs.tau.le hw.toSector.coef.le (k+z) (q-z)
  rw [he] at h₁
  refine (abs_sub_le _ (datumAt Z f m i (k+z) (q-z)) _).trans ?_
  rw [abs_sub_comm (patched ..)]
  refine (add_le_add (hz.data hs hc hw i) (h₁.trans (mul_le_mul_of_nonneg_left hρ
    (mul_nonneg (by norm_num) hw.toSector.coef.le)))).trans ?_
  rw [show 2*factor r τ*(396*(δ*t)) = 792*10^30*Jet.weight r τ t δ by
    rw [factor,Jet.weight];ring]
  linarith only [hs.weight_pos]

end Jet
end Moat
