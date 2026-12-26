module

public import Moat.ChordStability
public import Moat.Even

/-! # Oriented windows and pair multipliers on the discrete Brillouin zone
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

open Window
variable {δ d σ t u v : ℝ} {k l k' l' : Site L}

def Center (δ d u : ℝ) : Prop := δ + 2*d ≤ u ∧ u ≤ 1-δ-2*d

def gate (σ d u : ℝ) (k : Site L) : ℝ :=
  if 0 < σ*s k.1 then psi d u (c k.1) else 0

def pair (σ d u v : ℝ) (k l : Site L) : ℝ :=
  (gate σ d u k * gate σ d v l + gate σ d u l * gate σ d v k)/2

omit [NeZero L] in
theorem gate_bound (σ d u : ℝ) (k : Site L) : |gate σ d u k| ≤ 1 := by
  unfold gate
  split
  · exact psi_abs ..
  · norm_num

omit [NeZero L] in
theorem gate_active (hd : 0 < d) (h : gate σ d u k ≠ 0) :
    0 < σ*s k.1 ∧ |c k.1 - u| < 2*d := by
  unfold gate at h
  split at h
  · exact ⟨by assumption, psi_active hd h⟩
  · contradiction

omit [NeZero L] in
theorem gate_interior (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1)
    (hu : Center δ d u) (h : gate σ d u k ≠ 0) : Interior δ σ k := by
  obtain ⟨hs,hc⟩ := gate_active hd h
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  have hx : δ ≤ c k.1 := by linarith [hu.1]
  have hy : c k.1 ≤ 1-δ := by linarith [hu.2]
  refine ⟨hx,hy,?_⟩
  have hz : (σ*s k.1)^2 + c k.1^2 = 1 := by rw [mul_pow,hσ,one_mul,cs]
  nlinarith [mul_nonneg hδ.le (hδ.le.trans hx)]

omit [NeZero L] in
theorem pair_eq (u v d : ℝ) (hk : 0 < σ*s k.1) (hl : 0 < σ*s l.1) :
    pair σ d u v k l = sym d u v (mean k.1 l.1) (width k.1 l.1) := by
  have he : mean k.1 l.1 + width k.1 l.1 = c k.1 := by unfold mean width;ring
  have hf : mean k.1 l.1 - width k.1 l.1 = c l.1 := by unfold mean width;ring
  simp only [pair,gate,ite_eq_left hk,ite_eq_left hl,sym,Window.prod,he,hf,sub_neg_eq_add,←sub_eq_add_neg]

omit [NeZero L] in
theorem pair_bound (σ d u v : ℝ) (k l : Site L) : |pair σ d u v k l| ≤ 1 := by
  have he (x y : Site L) : |gate σ d u x * gate σ d v y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gate_bound ..)).trans (gate_bound ..)
  rw [pair,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le ..).trans (by linarith [he k l,he l k])

omit [NeZero L] in
theorem pair_active (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1)
    (hu : Center δ d u) (hv : Center δ d v) (h : pair σ d u v k l ≠ 0) :
    Interior δ σ k ∧ Interior δ σ l := by
  contrapose! h
  unfold pair
  have he : gate σ d u k * gate σ d v l = 0 := by
    by_contra hh
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hh
    exact h (gate_interior hδ hd hσ hu ha) (gate_interior hδ hd hσ hv hb)
  have hf : gate σ d u l * gate σ d v k = 0 := by
    by_contra hh
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hh
    exact h (gate_interior hδ hd hσ hv hb) (gate_interior hδ hd hσ hu ha)
  rw [he,hf];ring

theorem pair_stable_active (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hσ : σ^2 = 1) (ht : 0 ≤ t) (ht' : 100*t ≤ δ^7)
    (hu : Center δ d u) (hv : Center δ d v) (h : pair σ d u v k l ≠ 0)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |pair σ d u v k l - pair σ d u v k' l'| ≤ 1500*t/(δ^5*d^2) := by
  obtain ⟨hi,hj⟩ := pair_active hδ hd hσ hu hv h
  obtain ⟨hi',hj'⟩ := recover_sign hδ hδ' hσ ht ht' hi hj hk hl hk' hl' hp
  obtain ⟨ht₀,_,_,ht₁⟩ := small_errors hδ hδ' ht ht'
  obtain ⟨hm,hw⟩ := recover_mean hδ hδ' hσ ht ht₀ hi hj hk hl hk' hl' hp
  rw [pair_eq _ _ _ (hδ.trans_le hi.2.2) (hδ.trans_le hj.2.2),pair_eq _ _ _ hi' hj']
  refine (sym_stable hd ..).trans ((add_le_add
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.trans ht₁)
      (show (0:ℝ) ≤ 8 by norm_num)) hd.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (show d^2 ≤ d by nlinarith)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (show (0:ℝ) ≤ 66 by norm_num)) (sq_nonneg d))).trans ?_)
  field_simp
  linarith

theorem pair_stable (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hσ : σ^2 = 1) (ht : 0 ≤ t) (ht' : 100*t ≤ δ^7)
    (hu : Center δ d u) (hv : Center δ d v) (hk : Thin t k) (hl : Thin t l)
    (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |pair σ d u v k l - pair σ d u v k' l'| ≤ 1500*t/(δ^5*d^2) := by
  by_cases h : pair σ d u v k l ≠ 0
  · exact pair_stable_active hδ hδ' hd hd' hσ ht ht' hu hv h hk hl hk' hl' hp
  by_cases h' : pair σ d u v k' l' ≠ 0
  · rw [abs_sub_comm]
    exact pair_stable_active hδ hδ' hd hd' hσ ht ht' hu hv h' hk' hl' hk hl hp.symm
  rw [not_ne_iff.mp h,not_ne_iff.mp h',sub_zero,abs_zero]
  positivity

/-- One value per total momentum is enough even where the two particles coincide. -/
theorem multiplier (L : ℕ) [NeZero L]
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hσ : σ^2 = 1) (ht : 0 ≤ t) (ht' : 100*t ≤ δ^7)
    (hu : Center δ d u) (hv : Center δ d v) :
    ∃ U : Site L → ℝ, (∀ P, |U P| ≤ 1) ∧
      ∀ k l, Thin t k → Thin t l → |pair σ d u v k l - U (k+l)| ≤ 1500*t/(δ^5*d^2) := by
  have lemmaAt (P : Site L) : ∃ z : ℝ, |z| ≤ 1 ∧
      ∀ k l, Thin t k → Thin t l → k+l = P → |pair σ d u v k l - z| ≤ 1500*t/(δ^5*d^2) := by
    by_cases hh : ∃ x y, Thin t x ∧ Thin t y ∧ x+y = P
    · obtain ⟨x,y,hx,hy,hp⟩ := hh
      exact ⟨pair σ d u v x y,pair_bound ..,fun _ _ hk hl h =>
        pair_stable hδ hδ' hd hd' hσ ht ht' hu hv hk hl hx hy (h.trans hp.symm)⟩
    exact ⟨0,by norm_num,fun x y hx hy hp => False.elim (hh ⟨x,y,hx,hy,hp⟩)⟩
  choose U hU hU' using lemmaAt
  exact ⟨U,hU,fun k l hk hl => hU' _ k l hk hl rfl⟩

theorem trig_step (x z : ZMod L) :
    |c (x+z)-c x| ≤ |angle z| ∧ |s (x+z)-s x| ≤ |angle z| := by
  rw [c_sum,(trig_sum x z).2,add_comm (c x*s z)]
  unfold c s
  rw [←cos_add,←sin_add]
  exact ⟨by simpa using abs_cos_sub_cos_le (angle x+angle z) (angle x),
    by simpa using abs_sin_sub_sin_le (angle x+angle z) (angle x)⟩

def Tiny (t : ℝ) (z : Site L) : Prop := |angle z.1| ≤ t ∧ |angle z.2| ≤ t

theorem Thin.shift {z : Site L} (hk : Thin t k) (hz : Tiny t z) : Thin (3*t) (k+z) := by
  change |c (k.1+z.1)+c (k.2+z.2)-1| ≤ 3*t
  have h₁ := abs_le.mp ((trig_step k.1 z.1).1.trans hz.1)
  have h₂ := abs_le.mp ((trig_step k.2 z.2).1.trans hz.2)
  have h₃ := abs_le.mp hk.equation
  rw [abs_le]; constructor <;> linarith

omit [NeZero L] in
theorem gate_diff (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1) (hu : Center δ d u)
    (hc : |c k.1 - c k'.1| ≤ t) (hs : |s k.1-s k'.1| ≤ t) (ht : t < δ) :
    |gate σ d u k - gate σ d u k'| ≤ 4*t/d := by
  have hr : |σ*s k.1 - σ*s k'.1| ≤ t := by
    have ha : |σ| = 1 := by rw [←sqrt_sq_eq_abs,hσ,sqrt_one]
    rw [←mul_sub,abs_mul,ha,one_mul]
    exact hs
  have hz := (abs_nonneg _).trans hc
  by_cases hk : 0 < σ*s k.1
  · by_cases hl : 0 < σ*s k'.1
    · simp only [gate,ite_eq_left hk,ite_eq_left hl]
      exact (psi_lip hd ..).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hd.le)
    have he : gate σ d u k = 0 := by
      by_contra hn
      linarith [(gate_interior hδ hd hσ hu hn).2.2,(abs_le.mp hr).2]
    rw [he,gate,ite_eq_right hl,sub_zero,abs_zero]
    positivity
  have he : gate σ d u k' = 0 := by
    by_contra hn
    linarith [(gate_interior hδ hd hσ hu hn).2.2,(abs_le.mp hr).1]
  rw [he,gate,ite_eq_right hk,sub_zero,abs_zero]
  positivity

theorem gate_step {z : Site L} (k : Site L)
    (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1) (hu : Center δ d u)
    (hz : Tiny t z) (ht : t < δ) : |gate σ d u k - gate σ d u (k+z)| ≤ 4*t/d := by
  refine gate_diff hδ hd hσ hu ?_ ?_ ht
  · rw [abs_sub_comm];exact (trig_step k.1 z.1).1.trans hz.1
  · rw [abs_sub_comm];exact (trig_step k.1 z.1).2.trans hz.1

end Chords
end Moat
