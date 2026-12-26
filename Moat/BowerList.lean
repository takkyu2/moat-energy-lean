module

public import Moat.BowerSplit

/-! # All reflected packets in one bounded private list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bower
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {o e : Bool} {α₀ β ρ ξ Λ₀ : ℝ} {W : Finset (Site L)}

open Moat.Thicket
variable {X : Finset (Site L)} {z₀ : ℕ}

def list (X : Finset (Site L)) (z₀ : ℕ) (Z Y W : Finset (Site L)) (d α r w : ℝ) (n : ℕ) (p : Key L n) :=
  back X z₀ Z Y W (partner d α r w p.1 p.2.1 (Fan.width d p.2.2.1)) p.2.2.2

theorem included (X : Finset (Site L)) (z₀ : ℕ) (Z Y W : Finset (Site L)) (d α r w : ℝ) (o e : Bool) (i : Fin n) :
    Reed.contains (back X z₀ Z Y W (partner d α r w o e (Fan.width d i)))
      (list X z₀ Z Y W d α r w n) :=
  ⟨⟨fun k => (o,e,i,k),fun _ _ h => congrArg (fun p => p.2.2.2) h⟩,fun _ => rfl⟩

theorem inside (p : Thicket.Grid d α n) (hr : 0 < r) (hδ : r < δ)
    (X : Finset (Site L)) (z₀ : ℕ) (Z Y W : Finset (Site L)) (w : ℝ) : Receiver.inside δ (list X z₀ Z Y W d α r w n) := by
  rintro ⟨o,e,i,k⟩ q hq
  have hu : selected r w (Fan.width d i) ≤ r :=
    (min_le_left ..).trans (mul_le_of_le_one_right hr.le ((p.last i).trans (by linarith [p.small])))
  have hh : Shear.turn o q ∉ shell L (selected r w (Fan.width d i)) := by
    intro h
    have he : height (Shear.turn o q) ≤ selected r w (Fan.width d i) := mem_shell.mp h
    rw [Shear.turn_height] at he
    exact hδ.not_ge (hq.trans (he.trans hu))
  simp [list,back,Reed.back,partner,peer,cut,hh]

theorem bounds (hd : 0 < d) (hx : 0 < (X.card:ℝ)) (z₀ : ℕ) (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ))
    (hw : (W.card:ℝ) ≤ B*Z.card) (hb : 0 ≤ B) (α r w : ℝ) (n : ℕ) (k : Site L) :
    ∑ j, (list X z₀ Z Y W d α r w n j k)^2 ≤ 12*B := by
  have h (o e : Bool) : ∑ i : Fin n, ∑ l : Site L,
      (list X z₀ Z Y W d α r w n (o,e,i,l) k)^2 ≤ B*3 := by
    refine (sum_le_sum (s:=univ) (fun i _ =>
      Bower.square hx z₀ hz hy hw (partner d α r w o e (Fan.width d (i : Fin n))) k)).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (Thicket.square hd r w _ n (Shear.turn o k)) hb
  simp only [Key,Fintype.sum_prod_type,Fintype.sum_bool] at h ⊢
  linarith only [h true true,h true false,h false true,h false false]

theorem load (hψ : State .hard N ψ) (hd : 0 < d) (hx : 0 < (X.card:ℝ)) (z₀ : ℕ) (hz : 0 < (Z.card:ℝ))
    (hy : 0 < (Y.card:ℝ)) (hw : (W.card:ℝ) ≤ B*Z.card) (hb : 0 ≤ B)
    (α r w : ℝ) (n : ℕ) :
    ∑ j, Spectral.mass ψ (list X z₀ Z Y W d α r w n j) ≤ 12*B*N := by
  have he := sum_mass_le ψ (list X z₀ Z Y W d α r w n)
    (S:=univ) (fun _ k hk => (hk (mem_univ k)).elim) (bounds hd hx z₀ hz hy hw hb α r w n)
  rwa [occ,mode_mass hψ] at he

theorem area (hx : 0 < (X.card:ℝ)) (z₀ : ℕ) (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ))
    (hw : (W.card:ℝ) ≤ B*Z.card) (hb : 0 ≤ B) (d α : ℝ) (o e : Bool)
    (ht : 0 < selected r w τ) (htτ : selected r w τ ≤ τ) (hl : 1 ≤ selected r w τ*L) :
    ∑ k, Spectral.area (back X z₀ Z Y W (partner d α r w o e τ) k) ≤
      (B*(128000*τ*selected r w τ))*volume L := by
  refine (Bower.area_le hx z₀ hz hy hw _).trans ?_
  rw [partner,Canopy.area_turn,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mate_support _ _).area ht htτ hl) hb

end Bower
end Moat
