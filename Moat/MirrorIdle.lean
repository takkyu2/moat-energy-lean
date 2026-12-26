module

public import Moat.MirrorTest
public import Moat.ValveBox

/-! # Stability of private records under inverses and spatial smoothing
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


open LocalTest Guard Valve Moat.Dual
variable {T U : Op I X} {f : Space I X → ℂ} {F : J → Space I X → ℂ}
    {G : K → Space I X → ℂ}
omit [Nonempty I]

def hidden (r : ℝ) (f : Space I X → ℂ) := ∀ z, Outside r z → overlap z f = 0

theorem conceal (r : ℝ) (i : I) (f : X → ℂ) : hidden r (privateMode r i f) :=
  fun _ hz => hz i f

theorem hidden.scale (h : hidden r f) (s : ℝ) : hidden r (Guard.scale s f) := by
  intro z hz
  apply Record.orth_rev
  rw [Guard.overlap_scale,Record.orth_rev (h z hz),mul_zero]

theorem hidden.raise (h : hidden r f) : idle r (Moat.raise f) := by
  intro z hz w
  rw [lower_raise,h z hz,zero_smul,add_zero]

theorem idle_low (r : ℝ) (f : Space I X → ℂ) : idle r (Moat.lower f) :=
  fun z _ => lower_comm z f

theorem idle.comp (h : idle r T) (g : idle r U) : idle r (T ∘ₗ U) := by
  intro z hz w
  simp only [LinearMap.comp_apply,h z hz _,g z hz _]

theorem idle.plus (h : idle r T) (g : idle r U) : idle r (T + U) := by
  intro z hz w
  simp only [LinearMap.add_apply,map_add,h z hz _,g z hz _]

theorem idle.scale (h : idle r T) (a : ℂ) : idle r (a • T) := by
  intro z hz w
  simp only [LinearMap.smul_apply,map_smul,h z hz _]

theorem idle_sum {A : Type} (s : Finset A) {T : A → Op I X} (h : ∀ i, idle r (T i)) :
    idle r (∑ i ∈ s, T i) := by
  intro z hz w
  simp only [LinearMap.sum_apply,map_sum,h _ z hz _]

theorem hidden.seed (h : hidden r f) (ht : 0 < t) : idle r (Record.seed f ht) :=
  fun z hz => Record.seed_free ht (h z hz)

theorem idle_resolve (h : ∀ j, hidden r (F j)) (ht : 0 < t) :
    idle r (resolve F ht) :=
  fun z hz v => resolve_comm F v ht (fun j => h j z hz)

theorem idle_occ (h : ∀ j, hidden r (F j)) : idle r (occ F) := by
  intro z hz v
  simp only [lower_occ,fun j => h j z hz,zero_smul,sum_const_zero,add_zero]

theorem idle_gate (h : ∀ j, hidden r (F j)) (g : ∀ k, hidden r (G k)) (ht : 0 < t) :
    idle r (Valve.gate F G ht) := by
  refine (idle_occ h).comp (idle_resolve (F:=Guard.join F G) ?_ ht)
  rintro (j|k)
  · exact h j
  · exact g k

end Mirror
end Moat
