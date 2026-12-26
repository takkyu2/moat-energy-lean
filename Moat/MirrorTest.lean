module

public import Moat.MirrorGram
public import Moat.ScreenFree

/-! # Compression into the two-color tests without any change in the pair signal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mirror
open Color
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r s t : ℝ}

open Moat.Spectral Moat.Screen
variable {L : ℕ} [NeZero L] {J K : Type} [Fintype J] [Fintype K]
    {ψ : Wave (Site L)}


abbrev Op (I X : Type) := Module.End ℂ (Wave (Space I X))
abbrev Test (I : Type) (L : ℕ) := Site L → Op I (Site L)

def compress (r : ℝ) (T : Op I X) :=
  exitMap I r ∘ₗ T ∘ₗ enter I r

def tag (r : ℝ) (T : Test I L) : Tag L := fun x => compress r (T x)

def quiet (f : Space I X → ℂ) (T : Op I X) :=
  ∀ w, lower f (T w) = T (lower f w)

def Outside (r : ℝ) (z : Space I X → ℂ) := ∀ i f, overlap z (privateMode r i f) = 0

def idle (r : ℝ) (T : Op I X) := ∀ z, Outside r z → quiet z T

omit [Nonempty I] in
theorem idle.free {T : Op I X} (h : idle r T) (f : X → ℂ) :
    quiet (freeMode I r f) T := h _ fun i => free_apart r i f

theorem idle.residual {T : Op I X} (h : idle r T) (hr : 1 < r) (f : X → ℂ) :
    quiet (residualMode I r f) T := h _ fun i => residual_apart hr i f

theorem compress_bound (hr : 1 < r) (T : Op I X) (v : Wave (Bool × X)) :
    ‖compress r T v‖ ≤ ‖T (enter I r v)‖ :=
  Lift.shrink (ortho₂ I X hr) _

omit [Nonempty I] in
theorem compress_inner (r : ℝ) (T : Op I X) (v w : Wave X) :
    ⟪compress r T (split (flat Bool) v),split (flat Bool) w⟫_ℂ =
      ⟪T (record I r v),record I r w⟫_ℂ :=
  Lift.return_inner (rows₂ I r) _ _

theorem clean (hr : 1 < r) {T : Test I L} (ht : ∀ x, idle r (T x)) :
    Clean (tag r T) := by
  intro x f v
  exact Lift.adjoint_lower (ortho₂ I _ hr) v (T x) (spare f) ((ht x).residual hr f)

theorem limited (hr : 1 < r) {T : Test I L} (ht : ∀ x, idle r (T x))
    (hb : ∀ x w, ‖T x w‖ ≤ t * ‖w‖) :
    Limited (tag r T) t := by
  refine ⟨clean hr ht,fun x v => (compress_bound hr (T x) v).trans ?_⟩
  simpa only [enter,Lift.isometry (ortho₂ I _ hr)] using hb x (enter I r v)

theorem free (hr : 1 < r) {T : Site L → J → K → Op I (Site L)}
    (ht : ∀ x j k, idle r (T x j k)) (hb : Moat.Dual.Bound T 1) :
    Free (fun x j k => compress r (T x j k)) := by
  refine ⟨fun x v => ?_,fun x j k f v =>
    Lift.adjoint_lower (ortho₂ I _ hr) v _ _ ((ht x j k).residual hr f)⟩
  refine (sum_le_sum (fun j _ => sum_le_sum (fun k _ => pow_le_pow_left₀
    (norm_nonneg _) (compress_bound hr (T x j k) v) 2))).trans ?_
  simpa only [enter,Lift.isometry (ortho₂ I _ hr)] using hb x (enter I r v)

omit [Nonempty I] in
theorem pair (r : ℝ) (T : Test I L) (v : Wave (Site L)) (k q : Site L) :
    Spectral.atom v (tag r T) k q =
      ∑ x, (⟪T x (record I r v),record I r (leg v x k q)⟫_ℂ).re := by
  simp only [Spectral.atom,tag,dyed,compress_inner]

theorem packet_pair (hr : 1 < r) (i : I) (T : Test I L)
    (v : Wave (Site L)) (p q : Site L → ℝ) :
    bill (Spectral.atom v (tag r T)) (rank p q) =
      ∑ x, (⟪T x (record I r v),lower (privateMode r i (packet q x))
        (lower (privateMode r i (packet p x)) (record I r v))⟫_ℂ).re := by
  simp only [bill_rank,tag,dyed,compress_inner,private_lower hr]

end Mirror
end Moat
