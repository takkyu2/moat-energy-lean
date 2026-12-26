module

public import Moat.DillChange
public import Moat.WrenResponse
public import Moat.AsterAxis

/-! # Double smoothing of the sampled four-body profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.Transfer
open Moat.LZ hiding gap
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Chords Moat.Shear Moat.Tiles Moat.Ribbon Moat.Balsa
variable {L : ℕ} [NeZero L] {i o : Bool} {k u l m j ζ v₀ : Site L}
    {e τ δ θ b h : ℝ} {A Z W : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑺" => spin L o i

local notation "𝑫" => Offset.location
local notation "𝒄" => (C*w)

variable {α B R : ℝ}
local notation "𝒊" => Hyssop.sign o m
local notation "𝑹" => Balsa.spin L o (Hyssop.sign o m)

open Moat.Tray
variable {X : Finset (Site L)} {n : ℕ} {d : ℝ} {f : Site L → Site L → ℝ}
local notation "𝛥" => (2*(n:ℝ)*r)
local notation "𝑿" => (Cloud.part L r)

def blend (X : Finset (𝑲)) (n : ℕ) (f : 𝑲 → 𝑲 → ℝ) (k u : 𝑲) :=
  level X (fun l => level X (f l) n u) n k

theorem near (hx : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (he : ∀ l j, gap l k ≤ 2*𝛥 → gap j u ≤ 2*𝛥 → |f l j-a| ≤ b) :
    |blend X n f k u-a| ≤ b := by
  rw [blend,integrate]
  refine Wren.mean (nonnegative X n) (probability hx n) fun l hl => ?_
  rw [integrate]
  refine Wren.mean (nonnegative X n) (probability hx n) fun j hj => he _ _ ?_ ?_
  · exact (Aster.step k l).trans (mul_le_mul_of_nonneg_left (width hr hl) (by norm_num))
  exact (Aster.step u j).trans (mul_le_mul_of_nonneg_left (width hr hj) (by norm_num))

theorem active (hr : ∀ i ∈ X, gap i 0 ≤ r) (hp : blend X n f k u ≠ 0) :
    ∃ l j, gap l k ≤ 𝛥 ∧ gap j u ≤ 𝛥 ∧ f l j ≠ 0 := by
  obtain ⟨l,hl,h⟩ := Vane.level_at hr hp
  obtain ⟨j,hj,hp⟩ := Vane.level_at hr h
  exact ⟨l,j,hl,hj,hp⟩

theorem bound (hx : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (hf : ∀ k u, |f k u| ≤ C) (n : ℕ) (k u : 𝑲) :
    |blend X n f k u| ≤ C := by
  simpa using near (n:=n) (k:=k) (u:=u) (a:=0) (f:=f) hx hr
    (fun i j _ _ => by simpa using hf i j)

theorem move (l k m ζ : 𝑲) : gap (l-m) (k-ζ) ≤ 2*gap l k + 2*gap m ζ := by
  refine (gap_tri _ (k-m) _).trans (add_le_add ?_ ?_)
  · simpa only [sub_eq_add_neg] using gap_shift l k (-m)
  rw [sub_eq_add_neg,sub_eq_add_neg,add_comm k,add_comm k]
  have hn : gap (-m) (-ζ) = gap m ζ := spin_gap (o:=false) (i:=true) m ζ
  exact (gap_shift _ _ _).trans_eq (by rw [hn])

end Dill
end Moat
