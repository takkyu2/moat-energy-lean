module

public import Moat.VerbenaKinetic

/-! # Remove the low modes on the state before applying the charge identity
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Rowan
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
open Moat.Chords
open Moat.Ginkgo (send both transport cubic coeff weightedSum square)
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I]
    {S : Finset (Site L)} {r a σ : ℝ} {ψ : Wave (Site L)}
    {Y P : Site L → Site L → Site L → Wave (Space I (Site L))}
    {F : Site L → Site L → Wave (Space I (Site L))}
    {T : Verbena.Four L (Wave (Space I (Site L)))}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => main I r S
local notation "𝑽" => volume L
set_option maxHeartbeats 1000000


def selected (I : Type) [Fintype I] [Nonempty I] (r : ℝ) (S : Finset 𝑲)
    (ψ : Wave 𝑲) (k : 𝑲) :=
  (Aegis.high S k:ℂ) • record I r (mode k ψ)

def visible (S : Finset 𝑲) (k u l v : 𝑲) := k ∉ S ∧ u ∉ S ∧ l ∉ S ∧ v ∉ S

def kept (I : Type) [Fintype I] [Nonempty I] (r : ℝ) (S : Finset 𝑲)
    (ψ : Wave 𝑲) (k u l v : 𝑲) :=
  if visible S k u l v then record I r (Ginkgo.legs ψ k u l v) else 0

theorem remove (hr : 1 < r) (ψ : Wave 𝑲) (k u l v : 𝑲) (w : 𝑿) :
    ⟪put 𝑯 u (put 𝑯 l (put 𝑯 v w)),(g (momentum k):ℂ) • selected I r S ψ k⟫_ℂ =
    ⟪w,(g (momentum k):ℂ) • kept I r S ψ k u l v⟫_ℂ := by
  simp only [put_adj,map_smul,selected,through I hr,kept,visible,Aegis.high,
    Ginkgo.legs,PairLog.legs]
  split_ifs <;> simp_all

theorem realized (hr : 1 < r) (hσ : 0 < σ)
    (hs : ∀ k u l v, T k u l v ≠ 0 → σ^2 ≤ square k u l v) (ψ : Wave 𝑲) :
    (∑ k, (⟪cubic 𝑯 (coeff σ T) k,(g (momentum k):ℂ) • selected I r S ψ k⟫_ℂ).re) =
      Ginkgo.pairing T (kept I r S ψ) / (L:ℝ) / 𝑽 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  simp only [cubic,sum_inner,remove hr,Complex.re_sum]
  rw [eq_div_iff (volume_pos L).ne',eq_div_iff hl.ne']
  rw [show ∀ a : ℝ, a*𝑽*(L:ℝ) = (L:ℝ)*𝑽*a from fun _ => by ring]
  refine Ginkgo.exact_weight (B:=T) (G:=kept I r S ψ) hσ hs ?_ ?_
  · intro k u l v
    rw [kept,kept,← Ginkgo.cycle ψ k u l v,show visible S u l v k = visible S k u l v by
      apply propext;unfold visible;tauto]
  intro k u l v
  rw [kept,kept,show visible S k l v u = visible S k u l v by apply propext;unfold visible;tauto]
  rw [show Ginkgo.legs ψ k l v u = Ginkgo.legs ψ k u l v from
    PairLog.legs_rotate (mode k ψ) u l v]

end Rowan
end Moat
