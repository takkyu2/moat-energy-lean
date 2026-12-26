module

public import Moat.YarrowRow
public import Moat.SkeinNormal

/-! # Summed local contact inequality for an arbitrary created tensor
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yarrow
open Moat.Twill Moat.Skein
variable {L : ℕ} [NeZero L] {X : Type} [Fintype X] {r t d B : ℝ}
    {H F : Site L → X → ℂ} {V : Skein.Index L → Wave X}
local notation "𝑲" => Site L
local notation "𝑿" => Wave X
set_option maxHeartbeats 900000

def diagonal (d : ℝ) (F : 𝑲 → X → ℂ) (V : Skein.Index L → 𝑿) :=
  ∑ j, burden d j * ‖lower (F j.1) (V j)‖^2

def tracesCost (V : Skein.Index L → 𝑿) := ∑ x, Cradle.size (traceAt (two V x) x)

def original (H : 𝑲 → X → ℂ) (V : Skein.Index L → 𝑿) (x : 𝑲) :=
  Yarrow.pair H (two V x)

def rest (t A B C D E : ℝ) :=
  24*(4*t^2*(A+B) + 2*(B+C) + 4/t^2*D + E)

theorem tagged {I : Type} [Fintype I] (S : Finset I) (B : ℝ) :
    ∑ x, (if x ∈ S then B else 0) = S.card*B := by
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem result (hH : Cradle.Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hd : 0 < d)
    (ht : 1 ≤ t) (hc : ∀ x j, Yarrow.contract H (F x) (two V x) j =
      (r:ℂ) • traceAt (two V x) x j)
    (hb : ∀ x, Cradle.front (Skein.center d x) (two V x) ≤ B) (S : Finset 𝑲) :
    ∃ Z : 𝑲 → 𝑿, (∀ x ∈ S, Z x = 0) ∧
      ∑ x, ‖lower (F x) (Z x)‖^2 ≤ r^3*tracesCost V + (816/t^2)*fee d V ∧
      ∑ x, ‖original H V x-Z x‖^2 ≤
        rest t (diagonal d F V) (firstCost d H V) (pairCost d H V) (fee d V) (S.card*B) := by
  have hw (x i : 𝑲) : 1 ≤ Skein.center d x i := weight_min hd _
  refine ⟨fun x => sample H (F x) (Skein.center d x) t (two V x) S x,
    fun x hx => by simp [sample,hx],?_,?_⟩
  · have h := sum_le_sum (s:=univ) fun x _ => observation hH hr hr' (hw x) ht (hc x) S
    rwa [sum_add_distrib,←mul_sum,←mul_sum,front] at h
  have hh : (∑ x, centerCost (Skein.center d x) (F x) (two V x)) = diagonal d F V :=
    Skein.translate (fun j => burden d j * ‖lower (F j.1) (V j)‖^2)
  have he := sum_le_sum (s:=univ) fun x _ => residual (f:=F x) hH hr hr' (hw x) ht (hb x) S x
  simp only [sum_add_distrib,←mul_sum,front,mid,back,hh] at he
  rw [tagged] at he
  exact he

end Yarrow
end Moat
