module

public import Moat.BridgeMixed

/-! # Splitting the shell into its near and remote squares
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Bridge
open Moat.Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}

variable {w D : ℝ}


def Centered (ψ : Wave (Site L)) (T : Tag L) (r : ℝ) :=
  ∀ k l, Spectral.atom ψ T k l ≠ 0 → gap (k+l) 0 ≤ 18*r

theorem centered (hz : Admissible r Z) (ψ : Wave (Site L)) (T : Tag L) (a : ℝ) :
    Centered ψ (Screen.divided a (Screen.smooth Z r T)) r := by
  intro k l h
  by_contra! he
  rw [atom_divided,Screen.atom_smooth hz,Screen.χ,hz.values.2.2 _ he,
    zero_mul,mul_zero] at h
  contradiction

theorem restrict (hd : 0 < d) (he : Centered ψ T r) (hr : r ≤ d) (t : ℝ) :
    mixed ψ T (8*d) (8*d) t = 0 := by
  simp only [mixed,P,bill,rank]
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  by_cases ha : Spectral.atom ψ T k l = 0
  · rw [ha,mul_zero]
  by_cases hk : innerCut L (8*d) t k = 0
  · rw [hk,zero_mul,zero_mul]
  have hy := (occurs (by positivity : 0 < 8*d) hk).2
  have hh : |s (k.2+l.2)| ≤ 18*r :=
    (Opposite.sine_bound _).trans ((le_add_of_nonneg_left (step_nonneg ..)).trans (he k l ha))
  have hl : |s l.2| ≤ 8*(8*d) := by
    rw [(decode k.2 l.2).2]
    have hx : |c (k.2+l.2)*s k.2| ≤ |s k.2| := by
      rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (c_range _)
    refine (abs_sub ..).trans ((add_le_add (abs_factor ..) hx).trans ?_)
    linarith
  have hz : far (8*d) l = 0 := by
    rw [far,near_one (by positivity : 0 < 8*(8*d)) hl,sub_self]
  simp [outerCut,cut,hz]

theorem edge_cost (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (he : Centered ψ T r) (hr : r ≤ d) :
    |mixed ψ T (8*d) d h| ≤ missed ψ N δ h := by
  have hf := inner_unit L (8*d) h
  have hu : Spectral.mass ψ (outerCut L d h-outerCut L (8*d) h) ≤ escaped ψ N δ h :=
    le_sub_iff_add_le.mpr <| charge_complement hψ (outer_unit L d h) (outer_unit L (8*d) h)
      (fun _ hk => (rim_zero hs.delta hs.start (by linarith only [hs.small]) hs.narrow le_rfl hk).2)
  have ht : 2*area (innerCut L (8*d) h)+Spectral.mass ψ (innerCut L (8*d) h) ≤ 5*N := by
    have hl := hs.area (by linarith only [hs.pos] : d ≤ 8*d) (by linarith only [hs.pos])
    linarith only [hl,hf.mass_le hψ,Nat.cast_nonneg (α:=ℝ) N]
  have hh := (P_bound hψ.unit hm _ _).trans (sqrt_le_sqrt (mul_le_mul hu ht
    (add_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (mass_nonneg ..))
      (escaped_nonneg hψ δ h)))
  rw [P_sub,P_swap ψ T (outerCut L d h),P_swap ψ T (outerCut L (8*d) h),
    show P ψ T (innerCut L (8*d) h) (outerCut L (8*d) h) = 0 from restrict hs.pos he hr h,
    sub_zero] at hh
  exact hh

def shellCost (ψ : Wave (Site L)) (N : ℕ) (δ d h w : ℝ) :=
  3*missed ψ N δ h + 96000*toll ψ N d h + 36*cost ψ w

theorem paired_squares (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (he : Centered ψ T r) (hr : r ≤ d) (hhw : h ≤ w) (hwr : w ≤ r)
    (hn : (N:ℝ) ≤ w*volume L) :
    |measurement ψ T d h + P ψ T (outerCut L d w) (outerCut L d w)| ≤
      shellCost ψ N δ d h w := by
  have hd := hs.pos
  have hd' : 8*d ≤ 1/1000 := by linarith only [hs.small]
  have h₀ := P_shell hψ hm (hs.low.trans_le hhw) (by linarith)
    (hs.fine.trans (mul_le_mul_of_nonneg_right hhw (Nat.cast_nonneg _))) hn
  rw [←Across.partition L d w,P_add,P_add_right,P_add_right,P_swap ψ T (outerCut L d w)
    (innerCut L (8*d) w)] at h₀
  have h₁ := edge_cost hψ hm hs he hr
  have h₂ := variation hψ hm d (by positivity) hd' hs.low hhw (by linarith) hs.fine
  have h₃ := Opposite.radial hψ hm (by positivity) hd' hs.low hhw (by linarith) hs.fine
  have h₄ := Seam.change hψ hm hs (by linarith : d ≤ 8*d) (by linarith)
  unfold mixed at h₁ h₂
  unfold measurement at h₃ h₄ ⊢
  rw [abs_le,shellCost]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,
    abs_le.mp h₄,toll_mono ψ N hd hs.low (by linarith : 8*d ≤ 64*d)]

end Bridge
end Moat
