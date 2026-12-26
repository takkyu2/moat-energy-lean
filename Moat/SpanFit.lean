module

public import Moat.SpanSign

/-! # Lipschitz recovery in both coordinates up to exchanging the pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


theorem aligned (ht : 0 ≤ t) (ht' : 10^8*t ≤ r^2) (hk : Thin t k) (hl : Thin t l)
    (hr : 0 < r) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l')
    (hy : r*(|s k.2-s k'.2|+|s l.2-s l'.2|) ≤ 35200*t) :
    r*gap k k' ≤ 200000*t := by
  have ht₁ : 100*t ≤ r^2 := by linarith only [ht,ht']
  have hr' : r ≤ 1 := hv.ge.trans (s_range _)
  have hx := (tip ht₁ hk hr hr' hu).2
  have h₀ : r*|s k.2-s k'.2| ≤ 35200*t :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hr.le).trans hy
  have h := align_y ht' hk hk' hr hr' hu h₀
  have hm := recover_mean hr ht ht₁ hk hl hu hv hk' hl' hp
  have hh : |c l.1-c l'.1| ≤ 38000*t := by
    unfold mean at hm
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hm,abs_le.mp hk.equation,abs_le.mp hl.equation,
      abs_le.mp hk'.equation,abs_le.mp hl'.equation,abs_le.mp h.2,ht]
  have hs := separate ht₁ hk hl hr hu hv
  have he : r^2/4*|s k.1-s k'.1| ≤ 74000*t := by
    refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
    rw [←abs_mul,mul_sub]
    rw [(decode k.1 l.1).1,(decode k'.1 l'.1).1,←show k.1+l.1=k'.1+l'.1 from congrArg Prod.fst hp] at hh
    have hc := (abs_factor (k.1+l.1) (c k.1-c k'.1)).trans h.2
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp hc,ht]
  have hx' : |s k.1-s k'.1| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < r^2/4 by positivity)
    linarith only [ht',ht,he]
  have ha := unit_move (by linarith only [hx] : 3/4 ≤ |s k.1|) hx' h.2
  have hb : |c k.1-c k'.1| + |s k.1-s k'.1| + |c k.2-c k'.2| ≤ 141000*t :=
    by linarith only [ha,h.1,h.2,ht]
  unfold gap stepDist
  linarith only [(mul_le_of_le_one_left (by positivity) hr').trans hb,h₀,ht]

def Fit (D : ℝ) (k l k' l' : Site L) :=
    gap k k'+gap l l' ≤ D ∨ gap k l'+gap l k' ≤ D

theorem fit (ht : 0 ≤ t) (ht' : 10^8*t ≤ r^2) (hk : Thin t k) (hl : Thin t l)
    (hr : 0 < r) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    Fit (1000000*t/r) k l k' l' := by
  have he {p q : Site L} (hp' : Thin t p) (hq' : Thin t q) (hp : k+l=p+q)
      (h : r*(|s k.2-s p.2|+|s l.2-s q.2|) ≤ 35200*t) :
      gap k p + gap l q ≤ 1000000*t/r := by
    have hx := aligned ht ht' hk hl hr hu hv hp' hq' hp h
    have hv' := back_gap (k+l) l p
    rw [add_sub_cancel_right, hp,add_sub_cancel_left] at hv'
    rw [le_div_iff₀ hr]
    linarith only [hx,mul_le_mul_of_nonneg_left hv' hr.le]
  rcases matching hr ht (by linarith) hk hl hu hv hk' hl' hp with h|h
  · exact Or.inl (he hk' hl' hp h)
  exact Or.inr (he hl' hk' (hp.trans (add_comm ..)) h)

omit [NeZero L] in
theorem Fit.enlarge (h : Fit a k l k' l') (h' : a ≤ b) : Fit b k l k' l' :=
  h.imp (fun he => he.trans h') (fun he => he.trans h')

omit [NeZero L] in
theorem Fit.shift (h : Fit a k l k' l') (z : Site L) :
    Fit (a+gap l' z) k l k' z := by
  rcases h with h|h
  · exact Or.inl (by linarith only [h,gap_tri l l' z])
  exact Or.inr (by linarith only [h,gap_tri k l' z])

omit [NeZero L] in
theorem Fit.center (h : Fit a k l k' l') :
    ∃ z ∈ ({k,l} : Finset (Site L)), gap l' z ≤ a := by
  rcases h with h|h
  · exact ⟨l,by simp,by rw [gap_comm];linarith only [h,gap_nonneg k k']⟩
  exact ⟨k,by simp,by rw [gap_comm];linarith only [h,gap_nonneg l k']⟩

end SpanPair
end Moat
