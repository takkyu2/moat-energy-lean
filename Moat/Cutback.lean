module

public import Moat.ReceiverUniform
public import Moat.LadderFee

/-! # Removing the packet tails by charging one specified leg at a time
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {a b R₁ R₂ : ℝ} {M : Family L I J}

theorem transpose (M : Family L I J) (ψ : Wave (Site L))
    (f : I → Site L → ℝ) (g : J → Site L → ℝ) (S R : Finset (Site L)) :
    rect (Spectral.model ψ M f g) S R =
      rect (Spectral.model ψ (rev M) g f) R S := by
  rw [rect,rect,sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
  rw [Spectral.model,Spectral.model,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [atom_comm _ _ k q,rank,rank,mul_comm (f i k)]
  rfl

def toll (L N : ℕ) (ke w t h : ℝ) :=
  √ke * ((√(w*volume L)*√t+√N)/h)

theorem outside (hf : Packet d R₁ X P A f) (hg : Packet d R₂ Y Q A g)
    (hψ : State σ N ψ) (hm : Free M)
    (hh : 0 < h) (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ R₂) (hL : 1 ≤ t*L)
    (hS : ∀ k ∈ S, k ∉ shell L h) (hR : R ⊆ shell L t) :
    |rect (Spectral.model ψ M f g) S R| ≤ 10*A*toll L N (kinetic ψ) R₂ t h := by
  rw [model_rect]
  have hv := volume_pos L
  have hr := ht.trans_le htr
  have ha := hf.nonneg
  have hk := kinetic_nonneg ψ
  have hp := hm.probe_le hψ.unit (fun i => cut S (f i)) _ (by positivity)
    (hg.row ht ht' htr hL hR)
  have hs := (mass_cut ψ hf.sq ha S).trans
    (mul_le_mul_of_nonneg_left (occ_tail ψ hh hS) ha)
  have hu := (mass_cut ψ hg.sq ha R).trans (mul_le_mul_of_nonneg_left (occ_le hψ R) ha)
  refine le_of_sq_le_sq ?_ (by unfold toll; positivity)
  rw [sq_abs,tracePair]
  refine hp.trans ((mul_le_mul hs (add_le_add le_rfl hu)
    (add_nonneg (by positivity) (sum_nonneg fun _ _ => Spectral.mass_nonneg ..))
    (by positivity)).trans ?_)
  simp only [toll,mul_pow,div_pow,sq_sqrt hk]
  have he : 96*R₂*t*volume L + N ≤ 10^2*(√(R₂*volume L)*√t+√N)^2 := by
    have hx : (√(R₂*volume L)*√t)^2 = R₂*volume L*t := by
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt ht.le]
    linarith only [show 0 ≤ √(R₂*volume L)*√t*√N by positivity,hx,
      sq_sqrt (Nat.cast_nonneg (α:=ℝ) N), Nat.cast_nonneg (α:=ℝ) N,
      show 0 ≤ R₂*t*volume L by positivity]
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ A^2*(kinetic ψ/h^2) by positivity)
    using 1 <;> ring

end Cutback
end Moat
