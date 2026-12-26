module

public import Moat.OppositeDrift

/-! # Comparing nested averages until the radial resolution reaches the angular scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Localized Moat.Spectral Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {S T Z Y : Finset (Site L)} {M : Family L Unit Unit}
    {a b A : ℝ} {w z : Site L}


omit [NeZero L] in
theorem cost_add (L N : ℕ) (d r t a b u v : ℝ) :
    rangeCost L N d r t a b + rangeCost L N d r t u v =
      rangeCost L N d r t (a+u) (b+v) := by
  unfold rangeCost
  ring

omit [NeZero L] in
theorem cost_mono (L N : ℕ) (hd : radii d r) (t : ℝ) (ha : a ≤ u) (hb : b ≤ v) :
    rangeCost L N d r t a b ≤ rangeCost L N d r t u v := by
  have hx := hd.1
  have hr := hd.2.2.1
  unfold rangeCost
  gcongr

theorem charge_adjacent (hψ : State rep N ψ) (hm : Free M) (hf : Focus ψ M r)
    (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L) (hR : 1 ≤ r*L)
    (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 4*a)
    (hb : b ≤ min t (d*r)) (hz : Slant d a Z) (hy : Slant d b Y) :
    Side.Charged (bundle ψ M (smear Y (target L d r) - smear Z (target L d r))) ψ
      (shell L t) (rangeCost L N d r t (2*b) 2) := by
  rw [smear_difference]
  have hh := le_min_iff.mp hb
  have ha' := le_min_iff.mp (hab.trans hb)
  have he := charge hψ hm hf hd ht hL hR hy ha (by linarith)
    (local_diff hd hy hz hh.2 hh.1 ha'.2) (relative hd hz ha)
  have he' := charge hψ hm hf hd ht hL hR hz (ha.trans_le hab) hba
    (local_diff hd hz hy ha'.2 ha'.1 hh.2) (relative hd hy (ha.trans_le hab))
  refine (he.subtract he').increase ?_
  rw [cost_add]
  exact cost_mono _ _ hd _ (by linarith) (by norm_num)

def cap (t d r : ℝ) := if t ≤ d*r then 3*t else 5*d*r

theorem cap_le (ht : 0 ≤ t) : cap t d r ≤ 5*min t (d*r) := by
  unfold cap
  split
  · rename_i hh
    rw [min_eq_left hh]
    linarith
  rename_i hh
  rw [min_eq_right (le_of_not_ge hh)]
  exact le_of_eq (by ring)

theorem smaller_slant (hd : radii d r) (ht : 0 < t) :
    ∃ Z : Finset (Site L), Slant d (min t (d*r)) Z := by
  have hx := hd.1
  have hr := hd.2.2.1
  exact slant_exists hx (by linarith [hd.2.1]) (by positivity)
    ((min_le_right ..).trans (mul_le_of_le_one_right hx.le (by linarith [hd.small])))

theorem charge_nested (hψ : State rep N ψ) (hm : Free M) (hf : Focus ψ M r)
    (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L) (hR : 1 ≤ r*L)
    (hh : 0 < h) (hhr : h ≤ d*r) (hz : Slant d h Z)
    (j : ℕ) (hj : 4^j*h ≤ t) (hy : Slant d (min (4^j*h) (d*r)) Y) :
    Side.Charged (bundle ψ M (smear Y (target L d r) - smear Z (target L d r))) ψ
      (shell L t) (rangeCost L N d r t (cap (4^j*h) d r) (2*(j+1))) := by
  induction j generalizing Y with
  | zero =>
    rw [pow_zero,one_mul] at hj hy ⊢
    rw [min_eq_left hhr] at hy
    rw [cap,ite_eq_left hhr]
    refine (charge_adjacent hψ hm hf hd ht hL hR hh le_rfl (by linarith)
      (le_min hj hhr) hz hy).increase ?_
    exact cost_mono _ _ hd _ (by linarith) (by norm_num)
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj hy ⊢
    have hu : 0 < 4^j*h := by positivity
    have hv : 4^j*h ≤ t := by linarith
    by_cases hb : 4^j*h ≤ d*r
    · obtain ⟨X,hx⟩ := smaller_slant (L:=L) hd hu
      have he := ih hv hx
      rw [cap,ite_eq_left hb] at he
      rw [min_eq_left hb] at hx
      have ha := charge_adjacent hψ hm hf hd ht hL hR hu (le_min (by linarith) hb)
        (min_le_left ..) (min_le_min hj le_rfl) hx hy
      refine (ha.gap he).increase ?_
      rw [cost_add]
      refine cost_mono _ _ hd _ ?_ (by push_cast;linarith)
      unfold cap
      split
      · rename_i hc
        rw [min_eq_left hc]
        linarith
      rename_i hc
      rw [min_eq_right (le_of_not_ge hc)]
      linarith
    have hc : ¬4*(4^j*h) ≤ d*r := by linarith
    rw [min_eq_right (le_of_not_ge hc)] at hy
    have he := ih (Y:=Y) hv (by rw [min_eq_right (le_of_not_ge hb)];exact hy)
    rw [cap,ite_eq_right hb] at he
    rw [cap,ite_eq_right hc]
    exact he.increase (cost_mono _ _ hd _ le_rfl (by push_cast;linarith))

def unitCost (L N j : ℕ) (d r t : ℝ) :=
  10^50 * (t*√(volume L/r) + (j+1:ℝ)*√t*√(N/(d*r)))

theorem shorten (hd : radii d r) (ht : 0 < t) :
    min t (d*r) * √((d+t/r)*t*volume L)/(d*r) ≤ 2*(t*√(volume L/r)) := by
  have hr := hd.2.2.1
  have hx := hd.1
  have hv := volume_pos L
  have hm : 0 ≤ min t (d*r) := by positivity
  have h₁ : (min t (d*r))^2 ≤ t*(d*r) := by
    rw [sq];exact mul_le_mul (min_le_left ..) (min_le_right ..) hm ht.le
  have h₂ := pow_le_pow_left₀ hm (min_le_right ..) 2
  apply le_of_sq_le_sq _ (by positivity)
  simp only [div_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ (d+t/r)*t*volume L),
    sq_sqrt (by positivity : 0 ≤ volume L/r)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos hx hr).le,
    mul_le_mul_of_nonneg_right h₂ ht.le,mul_pos (pow_pos (mul_pos hx hr) 2) ht]

theorem simplify_cost (hd : radii d r) (ht : 0 < t) (N j : ℕ) :
    rangeCost L N d r t (7*min t (d*r)) (4*(j+1)) ≤ unitCost L N j d r t := by
  have hr := hd.2.2.1
  have hx := hd.1
  have hv := volume_pos L
  rw [rangeCost,unitCost,mul_div_assoc t (N:ℝ),sqrt_mul ht.le,mul_assoc (7:ℝ),mul_div_assoc (7:ℝ)]
  linarith only [shorten (L:=L) hd ht,show 0 ≤ t*√(volume L/r) by positivity,
    show 0 ≤ (j+1:ℝ)*√t*√(N/(d*r)) by positivity]

def error (ψ : Wave (Site L)) (M : Family L Unit Unit) (d r : ℝ) (Z : Finset (Site L)) :=
  bundle ψ M (source L d - smear Z (target L d r))

theorem total_charge (hψ : State rep N ψ) (hm : Free M) (hf : Focus ψ M r)
    (hd : radii d r) (hh : 0 < h) (hL : 1 ≤ h*L) (hR : 1 ≤ r*L)
    (hhd : d^4 ≤ h) (hhr : h ≤ d*r) (hz : Slant d h Z) (j : ℕ) :
    Side.Charged (error ψ M d r Z) ψ (shell L (4^j*h))
      (unitCost L N j d r (4^j*h)) := by
  have ht : 0 < 4^j*h := by positivity
  have hh' : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have he := hL.trans (mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _))
  have hb := mul_pos hd.1 hd.2.2.1
  have ha : 0 < min (4^j*h) (d*r) := by positivity
  obtain ⟨Y,hy⟩ := smaller_slant (L:=L) hd ht
  have h₀ := drift_charge hψ hm hd ht he ha le_rfl hy
  have h₁ := charge hψ hm hf hd ht he hR hy ha (by linarith)
    (local_error hd hy (min_le_right ..) (min_le_left ..)) (central hd ht (hhd.trans hh'))
  rw [smear_sub] at h₁
  have h₂ := charge_nested hψ hm hf hd ht he hR hh hhr hz j le_rfl hy
  refine ((h₀.gap h₁).gap h₂).increase ?_
  rw [cost_add,cost_add]
  refine le_trans ?_ (simplify_cost hd ht N j)
  exact cost_mono _ _ hd _ (by linarith only [cap_le (d:=d) (r:=r) ht.le]) (by linarith only [Nat.cast_nonneg (α:=ℝ) j])

end Opposite
end Moat
