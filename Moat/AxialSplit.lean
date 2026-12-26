module

public import Moat.AxialSpread

/-! # Separation of the two axes within each translated frame element
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

def cap (θ t : ℝ) (o : Bool) := cut (shell L t) (tip θ o)
def core (θ t : ℝ) (k : Site L) := ∑ o, cap θ t o k
def scarf (θ t u β : ℝ) (o : Bool) (k : Site L) := β*(cap θ u o k-cap θ t o k)
def parts (Z : Finset (Site L)) (e : Bool → Site L → ℝ) (p : Bool × Label L) :=
  list Z (e p.1) p.2

theorem cap_live (hθ : 0 < θ) (h : cap θ t o k ≠ 0) :
    height k ≤ t ∧ jac o k ≤ 2*θ := by
  rw [cap,cut] at h
  split at h
  next hm => exact ⟨mem_shell.mp hm,le_of_not_gt fun he => h (tip_off hθ he.le)⟩
  contradiction

theorem separate (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (hk : cap θ t false k ≠ 0) (hq : cap θ t true q ≠ 0) : 1/4 < gap k q := by
  have hu := cap_live hθ hk
  have hv := cap_live hθ hq
  have hc := axial_cos (η:=1/2) hu.1 (hu.2.trans (by linarith)) (by linarith) le_rfl
  have hs : |Chords.s k.1| ≤ jac true q + gap k q := (perturb true q k).1
  by_contra! hh
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hs.trans (by linarith only [hv.2,hθ',hh] :
    jac true q+gap k q ≤ 1/2)) 2
  have ha := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hb ha
  linarith only [cs k.1,ha,hb]

theorem split (h : Frame r Z) (hr : 28*r ≤ 1/4) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4)
    (ht : t ≤ 1/4) (p : Label L) :
    clip Z θ t (false,p) = 0 ∨ clip Z θ t (true,p) = 0 := by
  by_contra! hm
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hm.1
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hm.2
  change cap θ t false k*pair Z p k ≠ 0 at hk
  change cap θ t true q*pair Z p q ≠ 0 at hq
  have he := separate hθ hθ' ht (left_ne_zero_of_mul hk) (left_ne_zero_of_mul hq)
  have hu := live h (left_ne_zero_of_mul (right_ne_zero_of_mul hk))
  have hv := live h (left_ne_zero_of_mul (right_ne_zero_of_mul hq))
  rw [gap_comm] at hv
  linarith only [he,hu,hv,hr,gap_tri k p.1 q]

theorem combine (Z : Finset (Site L)) (θ t : ℝ) (p : Label L) :
    list Z (core θ t) p = clip Z θ t (true,p) + clip Z θ t (false,p) := by
  funext k
  simp only [list,core,Fintype.sum_bool,add_mul]
  rfl

end Axial
end Moat
