module

public import Moat.AcrossBands
public import Moat.SideTips

/-! # The contribution of the four tips to two orientations of the signal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


open Moat.Dual Moat.Spectral Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {a b h q : ℝ}
    {f g : Site L → ℝ}

variable {δ : ℝ}


theorem tips (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hrt : r ≤ 16*δ^2) (hk : k ∈ edges L (16*δ^2) r) :
    |s k.2| ≤ d ∨ (|s k.1| ≤ d ∧ 1/2 ≤ |s k.2|) := by
  have he := abs_le.mp (Thin.equation (mem_shell.mp (edges_subset L (16*δ^2) r hk)))
  have hx (x : ZMod L) (h : 1-48*δ^2 ≤ Chords.c x) : |s x| ≤ d := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs]
    nlinarith only [cs x,h,sq_nonneg (1-Chords.c x),pow_le_pow_left₀ (by positivity) hd 2,
      sq_nonneg δ]
  rcases mem_union.mp hk with hh|hh
  · have hb := abs_le.mp (mem_filter.mp hh).2
    exact Or.inl (hx _ (by linarith))
  have hb := abs_le.mp (mem_filter.mp hh).2
  refine Or.inr ⟨hx _ (by linarith),?_⟩
  have hh' : δ ≤ 1/100 := by linarith
  have ha : |Chords.c k.2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> nlinarith only [hb,he,hrt,hδ,hh',sq_nonneg δ]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  have hm := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hm ⊢
  linarith only [cs k.2,hm]

omit [NeZero L] in
theorem near_one (hd : 0 < d) (hk : |s k.2| ≤ d) : near d k = 1 :=
  shade_core hd hk

theorem tip_covered (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hrt : r ≤ 16*δ^2) (hrh : r ≤ h) (hk : k ∈ edges L (16*δ^2) r) :
    innerCut L d h k = 1 ∨ innerCut L d h (turn L k) = 1 := by
  have hx : 0 < d := by linarith
  have he := shell_mono L hrh (edges_subset L _ _ hk)
  have hs : turn L k ∈ shell L h := by rw [mem_shell,turn_g];exact mem_shell.mp he
  rcases tips hδ hd hd' hrt hk with ha|ha
  · exact Or.inl (by rw [innerCut,cut,ite_eq_left he,near_one hx ha])
  exact Or.inr (by rw [innerCut,cut,ite_eq_left hs,near_one hx (show |s (turn L k).2| ≤ d from ha.1)])

theorem rim_zero (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hrt : r ≤ 16*δ^2) (hrh : r ≤ h) (hk : k ∈ edges L (16*δ^2) r) :
    innerCut L (8*d) r k = innerCut L d h k ∧
    outerCut L d r k = outerCut L (8*d) r k := by
  have hx : 0 < d := by linarith
  have he := edges_subset L _ _ hk
  have hh := shell_mono L hrh he
  simp only [innerCut,outerCut,cut,ite_eq_left he,ite_eq_left hh,far,near]
  rcases tips hδ hd hd' hrt hk with ha|ha
  · rw [shade_core hx ha,shade_core (by positivity : 0 < 8*d) (by linarith : |s k.2| ≤ 8*d),
      shade_core (by positivity : 0 < 8*(8*d)) (by linarith : |s k.2| ≤ 8*(8*d))]
    exact ⟨rfl,rfl⟩
  rw [shade_off hx (by linarith : 2*d ≤ |s k.2|),
    shade_off (by positivity : 0 < 8*d) (by linarith : 2*(8*d) ≤ |s k.2|),
    shade_off (by positivity : 0 < 8*(8*d)) (by linarith : 2*(8*(8*d)) ≤ |s k.2|)]
  exact ⟨rfl,rfl⟩

theorem mass_turn (ψ : Wave (Site L)) (f : Site L → ℝ) :
    Spectral.mass (rotated ψ) f = ∑ k, (f (turn L k))^2*‖mode k ψ‖^2 := by
  unfold Spectral.mass
  symm
  refine Fintype.sum_equiv (turn L) _ _ (fun k => ?_)
  rw [turn_mode,rotated,embed_norm]

theorem tip_mass (ψ : Wave (Site L)) (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hrt : r ≤ 16*δ^2) (hrh : r ≤ h) :
    occ ψ (edges L (16*δ^2) r) ≤ Spectral.mass ψ (innerCut L d h) +
      Spectral.mass (rotated ψ) (innerCut L d h) := by
  rw [mass_turn,Spectral.mass,←sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (edges L (16*δ^2) r))
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun k hk => ?_
  rcases tip_covered hδ hd hd' hrt hrh hk with he|he
  · rw [he,one_pow,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  rw [he,one_pow,one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem charge_complement {E : Finset (Site L)}
    (hψ : State .hard N ψ) (hf : UnitMask f) (hg : UnitMask g)
    (he : ∀ k ∈ E, f k = g k) :
    Spectral.mass ψ (f-g) + occ ψ E ≤ N := by
  have hd : occ ψ E = ∑ k, if k ∈ E then ‖mode k ψ‖^2 else 0 := by
    rw [←sum_filter]
    simp [Spectral.occ]
  rw [←mode_mass hψ,Spectral.mass,hd,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [Pi.sub_apply]
  split
  · rename_i hk
    rw [he k hk,sub_self]
    simp
  rw [add_zero]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  have hx : |f k - g k| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hf k,hg k]
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem area_plus (f g : Site L → ℝ) : area (f+g) ≤ 2*area f + 2*area g := by
  simp only [area,mul_sum,←sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun k _ => by linarith only [sq_nonneg (f k-g k)]

theorem mass_plus (ψ : Wave (Site L)) (f g : Site L → ℝ) :
    Spectral.mass ψ (f+g) ≤ 2*Spectral.mass ψ f + 2*Spectral.mass ψ g := by
  simp only [Spectral.mass,mul_sum,←sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun k _ => by
    linarith only [mul_nonneg (sq_nonneg (f k-g k)) (sq_nonneg ‖mode k ψ‖)]

omit [NeZero L] in
theorem apart (hd : 0 < d) (k : Site L) : near d k * far d k = 0 := by
  rcases le_total |s k.2| (8*d) with hx|hx
  · simp [far,near,shade_core (by positivity : 0 < 8*d) hx]
  simp [near,shade_off hd (by linarith : 2*d ≤ |s k.2|)]

theorem apart_cut (hd : 0 < d) (h r : ℝ) (k : Site L) :
    innerCut L d h k * outerCut L d r k = 0 := by
  unfold innerCut outerCut cut
  split <;> split <;> simp only [mul_zero,zero_mul,apart hd]

theorem partition (L : ℕ) [NeZero L] (d r : ℝ) :
    innerCut L (8*d) r + outerCut L d r = radial L r := by
  funext k
  rw [Pi.add_apply,innerCut,outerCut,radial,cut,cut,cut,far]
  split <;> ring

end Across
end Moat
