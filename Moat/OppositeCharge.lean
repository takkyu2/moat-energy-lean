module

public import Moat.OppositeSize

/-! # A single slanted average controls both terms of the transfer estimate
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


variable {W : Data L}

theorem charge (hψ : State rep N ψ) (hm : Free M) (hf : Focus ψ M r)
    (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L) (hR : 1 ≤ r*L)
    (hz : Slant d a Z) (hb : 0 < b) (hba : b ≤ 4*a)
    (hl : Local d r t Z W) (hw : SmallOn W d r t (gain d r b)) :
    Side.Charged (bundle ψ M (smear Z W)) ψ (shell L t) (rangeCost L N d r t b 1) := by
  intro S T hs ht'
  rw [hl.restrict hf hs ht']
  obtain ⟨B,hB⟩ := hz.1
  have hv := volume_pos L
  have hx := hd.1
  have hr := hd.2.2.1
  have hg : 0 ≤ gain d r b := by unfold gain;positivity
  have ht₀ (l : Site L) (hl : l ∈ localized T d r t) : Thin t l :=
    mem_shell.mp (ht' (mem_filter.mp hl).1)
  have hh := weighted_smear (S:=S) (T:=localized T d r t)
    (by positivity) hψ.unit hm hB (clipped d r t W) (B:=univ)
    (fun _ _ _ _ => mem_univ _) (fun k _ l h => hw.clip hg k l (ht₀ l h))
    (fun l h => hw.charge hg hd ht hL hR l (ht₀ l h))
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (localized_count hd ht hL ht') (by norm_num : (0:ℝ) ≤ 8))
    (sq_nonneg _)).trans (comm_cost hd ht hb)
  have h₂ := (mul_le_mul_of_nonneg_left (occ_le hψ (localized T d r t))
    (by positivity)).trans (normal_cost hd ht hb hba hz N)
  have ho := occ_nonneg ψ S
  apply le_of_sq_le_sq _ (by unfold rangeCost;positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine hh.trans (mul_le_mul_of_nonneg_right ((add_le_add h₁ h₂).trans ?_) ho)
  rw [rangeCost,mul_add,add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem central (hd : radii d r) (ht : 0 < t) (ht' : d^4 ≤ t) :
    SmallOn (source L d - target L d r) d r t (gain d r (min t (d*r))) := by
  intro k l hl he
  have hr := hd.2.2.1
  have hx := hd.1
  simp only [Pi.sub_apply,source,target]
  rw [gain,le_div_iff₀ (by positivity),mul_comm]
  by_cases hs : 10^6*t ≤ d*r
  · have hq : Thin (10^6*t) l := by
      exact le_trans hl (by linarith only [ht])
    have hh := recover hd he.1 he.2.1 hq rfl hs
    rw [min_eq_left (by linarith only [hs,ht] : t ≤ d*r)]
    linarith only [hh,ht,ht']
  have hh : |near d k * near d l - lift d r (k+l)| ≤ 1 := by
    have hz := lift_range d r (k+l)
    have hm := mul_nonneg (near_range d k).1 (near_range d l).1
    have hu := (mul_le_of_le_one_right (near_range d k).1 (near_range d l).2).trans (near_range d k).2
    rw [abs_le]
    constructor <;> linarith
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ d*r) hh).trans ?_
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10^30),le_min_iff]
  constructor <;> linarith only [hs,ht,mul_pos hx hr]

theorem relative (hd : radii d r) (hy : Slant d b Y) (hb : 0 < b) :
    SmallOn (target L d r - smear Y (target L d r)) d r t (gain d r b) := by
  intro k l _ _
  simp only [Pi.sub_apply,smear_value,target,add_right_comm k _ l]
  refine (average_error hy.pos (lift d r (k+l)) (fun z => lift d r (k+l+z))).trans ?_
  rw [div_le_iff₀ hy.pos]
  refine (sum_le_card_nsmul _ _ (gain d r b) ?_).trans_eq (by rw [nsmul_eq_mul,mul_comm])
  intro z hz
  rw [gain,le_div_iff₀ (mul_pos hd.1 hd.2.2.1),mul_comm]
  exact ((hy.2.1 z hz).lift_change hd (k+l)).trans (by linarith)

end Opposite
end Moat
