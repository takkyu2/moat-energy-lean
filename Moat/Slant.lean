module

public import Moat.OppositeLift
public import Moat.ExpandShift

/-! # Anisotropic shifts with a finite buffer on the torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Localized
variable {a b : ℝ} {Z Y : Finset (Site L)} {w : Site L}

def Move (d a : ℝ) (w : Site L) :=
  |angle w.1| ≤ a/1000 ∧ |angle w.2| ≤ a/1000/d

def Slant (d a : ℝ) (Z : Finset (Site L)) :=
  (∃ Y, Buffer Z Y) ∧ (∀ w ∈ Z, Move d a w) ∧
    a^2*volume L ≤ 64000000*d*Z.card

omit [NeZero L] in
theorem Slant.pos (hz : Slant d a Z) : 0 < (Z.card:ℝ) := by
  obtain ⟨Y,h⟩ := hz.1
  exact h.1

theorem buffered {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ Z : Finset (Site L), (∃ Y, Buffer Z Y) ∧
      (∀ w ∈ Z, |angle w.1| ≤ x ∧ |angle w.2| ≤ y) ∧ x*y*volume L ≤ 64*Z.card := by
  obtain ⟨ha,hb⟩ := segment_size (L:=L) hx hx'
  obtain ⟨hc,he⟩ := segment_size (L:=L) hy hy'
  obtain ⟨W,hw,hw'⟩ := widen (L:=L) x
  obtain ⟨V,hv,hv'⟩ := widen (L:=L) y
  let Z := segment L x ×ˢ segment L y
  have hh : x*y*volume L ≤ 64*(Z.card:ℝ) := by
    rw [show Z = _ ×ˢ _ from rfl,card_product,Nat.cast_mul,volume]
    linarith only [mul_le_mul ha hc (by positivity) (by positivity)]
  have hl := volume_pos L
  refine ⟨Z,⟨W ×ˢ V,lt_of_not_ge ?_,?_,?_⟩,fun _ h =>
    ⟨hb _ (mem_product.mp h).1,he _ (mem_product.mp h).2⟩,hh⟩
  · intro hn
    linarith only [hn,hh,mul_pos (mul_pos hx hy) hl]
  · unfold Z
    rw [card_product,card_product]
    exact_mod_cast (Nat.mul_le_mul hw hv).trans_eq (by ring)
  intro p hp q hq
  exact mem_product.mpr ⟨hw' _ (mem_product.mp hp).1 _ (mem_product.mp hq).1,
    hv' _ (mem_product.mp hp).2 _ (mem_product.mp hq).2⟩

theorem slant_exists (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 < a) (ha' : a ≤ d) :
    ∃ Z : Finset (Site L), Slant d a Z := by
  obtain ⟨Z,hz,hw,he⟩ := buffered (L:=L) (x:=a/1000) (y:=a/1000/d) (by positivity)
    (by linarith) (by positivity) ((div_le_one hd).mpr (by linarith))
  refine ⟨Z,hz,hw,?_⟩
  field_simp at he
  linarith only [he]

omit [NeZero L] in
theorem Move.mono (hd : 0 < d) (h : Move d a w) (hh : a ≤ b) : Move d b w :=
  ⟨h.1.trans (by linarith),h.2.trans (div_le_div_of_nonneg_right (by linarith) hd.le)⟩

theorem Move.gap (hd : radii d r) (ha : a ≤ d*r) (h : Move d a w) (P : Site L) :
    Chords.gap (P+w) P ≤ r/100 := by
  refine (gap_tiny (t:=r/1000) P ⟨?_,?_⟩).trans (by linarith [hd.2.2.1])
  · exact h.1.trans (by
      linarith only [ha,mul_le_of_le_one_left hd.2.2.1.le (by linarith [hd.2.1] : d ≤ 1)])
  exact h.2.trans ((div_le_iff₀ hd.1).mpr (by linarith))

theorem Move.lift_change (hd : radii d r) (h : Move d a w) (P : Site L) :
    d*r*|lift d r P-lift d r (P+w)| ≤ a := by
  refine (drift hd P (P+w)).trans ?_
  have hx : |s P.1-s (P+w).1| ≤ a/1000 :=
    (abs_sub_comm ..).trans_le ((trig_step ..).2.trans h.1)
  have hy : |s P.2-s (P+w).2| ≤ a/1000/d :=
    (abs_sub_comm ..).trans_le ((trig_step ..).2.trans h.2)
  linarith only [hx,(le_div_iff₀ hd.1).mp hy,abs_nonneg (s P.1-s (P+w).1)]

theorem angle_loss (z : ZMod L) (hz : |angle z| ≤ 1/2) :
    |1-c z| ≤ |angle z|^2 := by
  have hx : stepDist z 0 ≤ 1 := by
    have ha := trig_step (0:ZMod L) z
    rw [zero_add] at ha
    rw [stepDist]
    linarith only [ha.1,ha.2,hz]
  rw [abs_of_nonneg (loss z hx).1]
  exact (loss z hx).2.1.trans (pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2)

theorem tangential (z p : ZMod L) (hz : |angle z| ≤ 1/2) :
    |c (p+z) - c p| ≤ |angle z|^2 + |s p| * |angle z| := by
  have hx := (abs_factor p (1-c z)).trans (angle_loss z hz)
  have hy : |s p * s z| ≤ |s p| * |angle z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)
  rw [c_sum,abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy]

def reach (d r t : ℝ) := 100000000*d+10*t/r

theorem Move.radial (hd : radii d r) (h : Move d a w) (ha : a ≤ d*r) (hat : a ≤ t)
    (hk : Thin t k) (hy : |s k.2| ≤ reach d r t) : Thin (10^6*t) (k+w) := by
  have hz₀ := abs_nonneg (angle w.2)
  have ht := (abs_nonneg _).trans hk
  have hh : |angle w.2| ≤ r/1000 := h.2.trans ((div_le_iff₀ hd.1).mpr (by linarith))
  have hh' : |angle w.2| ≤ d := hh.trans (by linarith [hd.1,hd.2.2.2])
  have hg : d*|angle w.2| ≤ t/1000 := by linarith only [(le_div_iff₀ hd.1).mp h.2,hat]
  have hu : 10*t/r*|angle w.2| ≤ t/100 := by
    refine (mul_le_mul_of_nonneg_left hh (div_nonneg (by positivity) hd.2.2.1.le)).trans_eq ?_
    have := hd.2.2.1
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_right hy hz₀
  rw [reach,add_mul] at hm
  have hsq : |angle w.2|^2 ≤ t/1000 :=
    (by rw [sq];exact (mul_le_mul_of_nonneg_right hh' hz₀).trans hg)
  have hs := tangential w.2 k.2 (by linarith [hd.2.1])
  have hx := (trig_step k.1 w.1).1.trans h.1
  change |c (k.1+w.1)+c (k.2+w.2)-1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hk.equation,abs_le.mp hx,abs_le.mp hs,hsq,hg,hu,hm,hat,ht]

end Opposite
end Moat
