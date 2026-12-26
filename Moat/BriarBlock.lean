module

public import Moat.BriarRail

/-! # A single cyclic ordering with resolved transverse measure
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Briar
open Moat.Chords Moat.Skein Moat.Tray Moat.Atlas
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J] {n : ℕ}
    {σ t d w R e B C D α u θ : ℝ}
    {k p q : Site L} {x y : Index L}
    {S : Finset (Site L)}
local notation "𝑽" => volume L

variable {κ ν τ : Index L → Site L}
    {f h : Site L → ℝ} {A : Site L → J → ℝ} {m : Site L → Site L → ℝ}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))
local notation "𝛅" => (4*(n:ℝ)*step L)

local notation "𝑴" => rail m f h A κ ν τ
local notation "𝛀" => (Briar.amount n B C D)


def budget (n : ℕ) (B C D R e σ : ℝ) :=
  premium n * Briar.amount n B C D * (72*R^2*e/σ)

theorem block (hd : 0 < d) (hl : step L ≤ d) (hσ : step L/d ≤ σ) (hn : 32*n*step L ≤ σ)
    (hk : Path κ) (hp : Path ν) (hq : Path τ) (hP : Path (fun z => κ z+ν z))
    (hz : ∀ z, κ z+ν z+τ z = kt z)
    (hrot : ∀ z, PairLog.sumSq (κ z) (ν z) (τ z) = 𝒮 z)
    (hm : SoftPair d B n m) (hf : Soft d C n f) (hh : Soft d 1 n h)
    (hA : Coeff d D n A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm' : hit n S m) (hf' : ∀ P, f P ≠ 0 → gap P 0+𝛅 ≤ R)
    (hh' : ∀ q, h q ≠ 0 → σ^2 ≤ height q^2)
    (hs : ∀ z, ∑ p, ∑ q, tax σ R S (κ (z,p,q)) (ν (z,p,q)) (τ (z,p,q)) ≤
      72*R^2*e/σ*𝑽^2) :
    Regular d (budget n B C D R e σ) n (toSymbol (Tray.transfer σ 𝑴)) := by
  have hv := volume_pos L
  have hr : 0 ≤ 𝛀 := by unfold Briar.amount; positivity
  have ht := premium_pos n
  have hc : Cut σ 𝑴 := by
    intro z hv
    rw [← hrot z]
    exact (hh' _ (live hv).2.2).trans
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine Tray.regular (U:=fun z => premium n*𝛀/𝑽^2*tax σ R S (κ z) (ν z) (τ z)) ?_ ?_
  · intro z
    unfold tax
    split
    · have hx := Tray.propagate hd hl hσ hn hc (smooth hk hp hq hP hz hm hf hh hA z)
      simpa only [PairLog.propagator,hrot z] using hx
    next hg =>
      rw [mul_zero]
      refine At.vanish (by simp [Ball]) ?_ d
      intro y hy
      have he : 𝑴 y = 0 := by_contra fun h => hg (near hk hp hP hm' hf' hy h)
      funext j
      simp only [Tray.transfer,he,Pi.zero_apply,mul_zero]
  intro z
  simp only [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hs z) (by positivity : 0 ≤ premium n*𝛀/𝑽^2)).trans_eq
    (by unfold budget;field_simp)

end Briar
end Moat
