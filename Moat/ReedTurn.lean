module

public import Moat.ReedGain
public import Moat.SideTurn

/-! # Exchange of axes commutes with adding the two colours
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Reed
open Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Aperture Moat.Cloud Moat.Across Moat.Spectral Moat.Pane
variable {Z Y W : Finset (Site L)} {s ε b a τ β h m w u : ℝ}
    {f g p₀ χ : Site L → ℝ} {N n : ℕ} {ψ : Wave (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i j l : I}
    {U : J → Site L → ℝ}
open Moat.Mirror Moat.Dual Moat.Record Moat.Receiver Moat.Localized
variable {T : Mirror.Test I L} {T₀ : Bool → Mirror.Test I L}
    {Q : Site L → Site L → ℝ} {y : Site L} {c : ℝ}
section
variable {X : Type} (e : X ≃ X)

theorem blank : embedOcc e.toEmbedding 0 = 0 := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact embed_apply e.toEmbedding 0 x

theorem twice (he : Function.Involutive e) (ψ : Wave X) :
    embedWave e.toEmbedding (embedWave e.toEmbedding ψ) = ψ := by
  have h (m : Occ X) : embedOcc e.toEmbedding (embedOcc e.toEmbedding m) = m := by
    funext x
    conv => lhs; rw [← he x]
    rw [show e (e x) = e.toEmbedding (e.toEmbedding x) from rfl, embed_apply, embed_apply]
  rw [ket_expansion ψ, map_sum, map_sum]
  simp only [map_smul,embed_basis,h]

theorem create (x : X) (ψ : Wave X) :
    cre (e x) (embedWave e.toEmbedding ψ) = embedWave e.toEmbedding (cre x ψ) := by
  rw [ket_expansion ψ, map_sum, map_sum, map_sum, map_sum]
  change (∑ m ∈ ψ.support, cre (e.toEmbedding x) _) = _
  simp only [map_smul,embed_basis,cre_basis,embed_add,embed_atom,embed_apply]

variable [Fintype X]

theorem bring (z : X → ℂ) (ψ : Wave X) :
    lower z (embedWave e.toEmbedding ψ) = embedWave e.toEmbedding (lower (z ∘ e) ψ) := by
  rw [lower_apply,lower_apply,map_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [map_smul,←embed_ann]
  rfl

theorem send (z : X → ℂ) (ψ : Wave X) :
    raise z (embedWave e.toEmbedding ψ) = embedWave e.toEmbedding (raise (z ∘ e) ψ) := by
  rw [raise_apply,raise_apply,map_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [map_smul,←create]
  rfl

end

def spin (L : ℕ) := Equiv.prodCongr (Equiv.refl Bool) (Side.turn L)

def rot (L : ℕ) := embedWave (spin L).toEmbedding

omit [NeZero L] in
theorem twice_rot (φ : Wave (Bool × Site L)) : rot L (rot L φ) = φ :=
  twice (spin L) (fun _ => rfl) φ

omit [NeZero L] in
theorem row (k : Site L) :
    Color.rows (Color.flat Bool) (Side.turn L k) ∘ spin L =
      Color.rows (Color.flat Bool) k := by
  funext x
  simp only [Function.comp_apply,Color.rows,show (spin L x).2 = Side.turn L x.2 from rfl,
    (Side.turn L).injective.eq_iff]
  by_cases hx : x.2 = k <;> simp [hx, Color.flat]

theorem layer (N : ℕ) (ψ : Wave (Site L)) :
    Lift.sectorMap (Color.rows (Color.flat Bool)) N (Side.rotated ψ) =
      rot L (Lift.sectorMap (Color.rows (Color.flat Bool)) N ψ) := by
  induction N generalizing ψ with
  | zero =>
    have h := embed_value (Side.turn L).toEmbedding ψ 0
    rw [blank] at h
    rw [Lift.zero,Lift.zero,Side.rotated,h,rot,map_smul,embed_basis,blank]
  | succ n ih =>
    rw [Lift.succ,Lift.succ,map_smul,map_sum]
    congr 1
    symm
    refine Fintype.sum_equiv (Side.turn L) _ _ fun x => ?_
    have h : ann (Side.turn L x) (Side.rotated ψ) = Side.rotated (ann x ψ) :=
      embed_ann (Side.turn L).toEmbedding x ψ
    rw [h,ih,rot,send,row]

theorem dye (ψ : Wave (Site L)) :
    dyed (Side.rotated ψ) = rot L (dyed ψ) := by
  unfold dyed Color.split Side.rotated
  rw [ket_expansion ψ,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_smul,embed_basis,Lift.lift_basis,embed_number]
  rw [←layer,Side.rotated,embed_basis]

end Reed
end Moat
