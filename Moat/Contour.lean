module

public import Moat.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Eight arcs covering the moat in a principal Brillouin zone
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

namespace Contour

def curve : Set Momentum :=
  {q | |q.1| ≤ π ∧ |q.2| ≤ π ∧ g q = 0}

/-- First interchange the coordinates if requested, then choose their signs. -/
abbrev Arc := Bool × Bool × Bool

def sign (s : Bool) : ℝ := if s then -1 else 1

def coord (z : ℝ) := z^4 / 2
def xangle (z : ℝ) := arccos (coord z)
def yangle (z : ℝ) := arccos (1-coord z)

def act (e : Arc) (x y : ℝ) : Momentum :=
  (sign e.2.1 * (if e.1 then y else x),sign e.2.2 * (if e.1 then x else y))

def arc (e : Arc) (z : ℝ) := act e (xangle z) (yangle z)

def grad (p : Momentum) : Momentum := (-sin p.1,-sin p.2)

def length₂ (v : Momentum) : ℝ := √(v.1^2+v.2^2)

def J (q : Momentum) : ℝ := |sin q.2|
def cost (q : Momentum) : ℝ := 4 * π * J q

variable {z : ℝ}

@[simp] theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]
@[simp] theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> simp [sign]
@[simp] theorem cos_sign (s : Bool) (x : ℝ) : cos (sign s * x) = cos x := by
  cases s <;> simp [sign]

@[simp] theorem sin_sign (s : Bool) (x : ℝ) : sin (sign s * x) = sign s * sin x := by
  cases s <;> simp [sign]

theorem coord_bound (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ coord z ∧ coord z ≤ 1/2 := by
  rw [coord]
  exact ⟨by positivity,div_le_div_of_nonneg_right (pow_le_one₀ hz.1 hz.2) (by norm_num)⟩

theorem coord_inside (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    0 < coord z ∧ coord z < 1/2 := by
  have h := hz.1
  rw [coord]
  exact ⟨by positivity,div_lt_div_of_pos_right (pow_lt_one₀ h.le hz.2 (by decide)) (by norm_num)⟩

theorem cos_x (hz : z ∈ Set.Icc (0:ℝ) 1) : cos (xangle z) = coord z := by
  obtain ⟨h,h'⟩ := coord_bound hz
  exact cos_arccos (by linarith) (by linarith)

theorem cos_y (hz : z ∈ Set.Icc (0:ℝ) 1) : cos (yangle z) = 1 - coord z := by
  obtain ⟨h,h'⟩ := coord_bound hz
  exact cos_arccos (by linarith) (by linarith)

theorem arc_mem (e : Arc) (hz : z ∈ Set.Icc (0:ℝ) 1) : arc e z ∈ curve := by
  have hx : |xangle z| ≤ π := (abs_of_nonneg (arccos_nonneg _)).trans_le (arccos_le_pi _)
  have hy : |yangle z| ≤ π := (abs_of_nonneg (arccos_nonneg _)).trans_le (arccos_le_pi _)
  rcases e with ⟨b,s,t⟩
  cases b <;> simp [curve,arc,act,g,hx,hy,abs_mul,cos_x hz,cos_y hz]

theorem coords_of_point {p : Momentum} (h : p ∈ curve) :
    0 ≤ cos p.1 ∧ 0 ≤ cos p.2 ∧ cos p.1 + cos p.2 = 1 := by
  have he : cos p.1 + cos p.2 - 1 = 0 := h.2.2
  exact ⟨by linarith [cos_le_one p.2],by linarith [cos_le_one p.1],by linarith⟩

theorem coord_surj {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, coord z = c := by
  have hh : 0 ≤ 2*c := by positivity
  refine ⟨√(√(2*c)),⟨sqrt_nonneg _,?_⟩,?_⟩
  · exact sqrt_le_one.mpr (sqrt_le_one.mpr (by linarith))
  · rw [coord,show ∀ x : ℝ, x^4 = (x^2)^2 from fun x => by ring,
      sq_sqrt (sqrt_nonneg _),sq_sqrt hh]; ring

theorem choose_sign (x : ℝ) (h : |x| ≤ π) : ∃ s : Bool, sign s * arccos (cos x) = x := by
  rcases le_total 0 x with h₁ | h₁
  · exact ⟨false,by simp [sign,arccos_cos h₁ ((le_abs_self x).trans h)]⟩
  · refine ⟨true,?_⟩
    rw [←cos_neg,arccos_cos (by linarith) ((neg_le_abs x).trans h)]
    simp [sign]

theorem cover {p : Momentum} (h : p ∈ curve) :
    ∃ e : Arc, ∃ z ∈ Set.Icc (0:ℝ) 1, arc e z = p := by
  obtain ⟨hx,hy,he⟩ := coords_of_point h
  obtain ⟨s,hs⟩ := choose_sign _ h.1
  obtain ⟨t,ht⟩ := choose_sign _ h.2.1
  rcases le_total (cos p.1) (cos p.2) with hl|hl
  · obtain ⟨z,hz,hx'⟩ := coord_surj hx (by linarith)
    refine ⟨(false,s,t),z,hz,?_⟩
    simp [arc,act,xangle,yangle,hx',show 1-cos p.1 = cos p.2 by linarith,hs,ht]
  · obtain ⟨z,hz,hy'⟩ := coord_surj hy (by linarith)
    refine ⟨(true,s,t),z,hz,?_⟩
    simp [arc,act,xangle,yangle,hy',show 1-cos p.2 = cos p.1 by linarith,hs,ht]

theorem label (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    min (cos (arc e z).1) (cos (arc e z).2) = coord z ∧
      (e.1 = true ↔ cos (arc e z).2 < cos (arc e z).1) ∧
      (e.2.1 = true ↔ (arc e z).1 < 0) ∧ (e.2.2 = true ↔ (arc e z).2 < 0) := by
  have ⟨ha,hb⟩ := coord_inside hz
  have hc : coord z < 1 - coord z := by linarith
  have hn := Set.Ioo_subset_Icc_self hz
  have hx : 0 < xangle z := arccos_pos.mpr (by linarith)
  have hy : 0 < yangle z := arccos_pos.mpr (by linarith)
  have hsgn (s : Bool) {x : ℝ} (h : 0 < x) : s = true ↔ sign s * x < 0 := by
    cases s <;> simp [sign,h,not_lt.mpr h.le]
  rcases e with ⟨b,s,t⟩
  cases b <;> simp [arc,act,cos_x hn,cos_y hn,hc,not_lt.mpr hc.le,
    min_eq_left hc.le,min_eq_right hc.le,←hsgn _ hx,←hsgn _ hy]

theorem arc_injective {e d : Arc} {w : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hw : w ∈ Set.Ioo (0:ℝ) 1) (h : arc e z = arc d w) : e = d ∧ z = w := by
  have hm := label e hz
  rw [h] at hm
  have hn := label d hw
  constructor
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact Bool.eq_iff_iff.mpr (hm.2.1.trans hn.2.1.symm)
    · exact Bool.eq_iff_iff.mpr (hm.2.2.1.trans hn.2.2.1.symm)
    · exact Bool.eq_iff_iff.mpr (hm.2.2.2.trans hn.2.2.2.symm)
  · have he := hm.1.symm.trans hn.1
    unfold coord at he
    exact (pow_left_inj₀ hz.1.le hw.1.le (by decide : (4:ℕ) ≠ 0)).mp
      ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp he)

theorem continuous_arc (e : Arc) : Continuous (arc e) := by
  rcases e with ⟨b,s,t⟩
  unfold arc act xangle yangle coord
  cases b <;> simp <;> constructor <;> fun_prop

end Contour
end Moat
