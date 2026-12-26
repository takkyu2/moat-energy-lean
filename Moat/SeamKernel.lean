module

public import Moat.SeamFilter

/-! # Operator bounds and exact multiplier for the aligned-pair component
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


open Moat.Localized

def pass (f : Site L → ℝ) (T : Tag L) : Tag L :=
  fun x => ∑ y, Spectral.packet f x y • T y

theorem pass_apply (f : Site L → ℝ) (T : Tag L) (x : Site L) (φ : Ink L) :
    pass f T x φ = ∑ y, Spectral.packet f x y • T y φ := by
  simp only [pass,LinearMap.sum_apply,LinearMap.smul_apply]

theorem packet_sum (hz : 0 < (Z.card:ℝ)) (he : (Y.card:ℝ) ≤ 10000*Z.card) (x : Site L) :
    ∑ y, ‖Spectral.packet (Cloud.avg Z (Cloud.base Y)) x y‖ ≤ 100 := by
  simp only [avg_packet,base_eq,norm_mul,brick_norm,div_mul_eq_mul_div,←sum_div]
  rw [div_le_iff₀ (frac_pos hz)]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (frac_pos hz).le)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun y => ‖kernel Z x y‖)
    (fun y => ‖kernel Y x y‖)).trans ?_
  change weight (kernel Z x)*weight (kernel Y x) ≤ _
  rw [kernel_weight,kernel_weight,frac]
  have hv := volume_pos L
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left he hz.le]

theorem pass_bound (hs : Solo T) (hd : 0 < d) (hd' : d ≤ 1/1000) (hl : 1 ≤ d^2*L) :
    Screen.Limited (pass (filterπ L d) T) 100 := by
  have hz : 0 < ((slab L d).card:ℝ) := by
    linarith only [slab_card L hd (by linarith),mul_pos (sq_pos_of_pos hd) (volume_pos L)]
  have he : ((edge L d).card:ℝ) ≤ 10000*(slab L d).card := by
    linarith only [slab_card L hd (by linarith),edge_card hd hd' hl,hz]
  have hc : Screen.Clean T := fun x => hs.2 x () ()
  constructor
  · intro x z φ
    simp only [pass_apply,map_sum,map_smul,hc _ z φ]
  intro x φ
  rw [pass_apply]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (packet_sum hz he x) (norm_nonneg φ)))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact le_of_sq_le_sq (by simpa only [Fintype.sum_unique,one_mul] using hs.1 y φ) (norm_nonneg _)

theorem swap_packet (f : Site L → ℝ) (x y : Site L) :
    conj (Spectral.packet f x y) = Spectral.packet f y x := by
  simp only [Spectral.packet,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact sum_congr rfl fun k _ => by ring

theorem leg_filter (f : Site L → ℝ) (ψ : Wave (Site L)) (y k q : Site L) :
    ∑ x, Spectral.packet f y x • dyed (leg ψ x k q) =
      (f (k+q):ℂ) • dyed (leg ψ y k q) := by
  simp only [dyed,leg,map_smul,smul_smul,←sum_smul,product_plane,←mul_div_assoc,
    ←sum_div,Screen.packet_plane]

theorem atom_pass (f : Site L → ℝ) (ψ : Wave (Site L)) (T : Tag L) (k q : Site L) :
    Spectral.atom ψ (pass f T) k q = f (k+q)*Spectral.atom ψ T k q := by
  simp only [Spectral.atom,pass_apply,sum_inner,inner_smul_left,swap_packet,Complex.re_sum,
    ←inner_smul_right]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [←Complex.re_sum,←inner_sum,leg_filter,inner_smul_right,Complex.re_ofReal_mul]

end Seam
end Moat
