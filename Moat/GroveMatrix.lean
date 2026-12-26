module

public import Moat.GroveRow

/-! # Finite differences for a transverse pair with a single high leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Atlas Moat.Tray
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
  {x y z v : Index L} {n : ℕ} {a b d t B C D σ α η R e : ℝ}
  {P k p q : Site L} {ρ : Index L → Site L}
local notation "𝑉" => volume L
local notation "𝒮" => (fun x : Index L => pairSq (first x) (kp x))
local notation "𝜂" => (e*α/10^9)

open Moat.Shear Moat.Compass
local notation "𝒜" => (fun P : Site L => ∃ o k l, Arc α (e*α/10^9) σ o P k l)

variable {M : Site L → Site L → J → ℝ}
    {f : Site L → ℝ} {F : Site L → J → ℝ}
local notation "𝜙" => (fun x : Index L => M (first x) (kp x))

def patch (α η t : ℝ) (M : Site L → Site L → J → ℝ) :=
  ∀ k p, M k p ≠ 0 → ∃ o i j, Compass.Pair α η t o (k+p) i j

theorem nearby (h : Mesh L n d e α t R σ) (hp : patch α 𝜂 t M)
    (hy : Reach n x y) (hm : 𝜙 y ≠ 0) : 𝒜 x.1 := by
  obtain ⟨o,k,l,⟨hk,hl,hg,hj,hc,hq⟩⟩ := hp _ _ hm
  rw [Skein.first,kp,sub_add_cancel] at hg
  have he : gap x.1 y.1 ≤ 4*n*step L := spread (paths L).1 hy
  have ht := mul_nonneg (by positivity : 0 ≤ 4*(n:ℝ)) (step_pos L).le
  have hh : Compass.Pair α 𝜂 (t+4*n*step L) o x.1 k l :=
    ⟨hk.trans (le_add_of_nonneg_right ht),hl.trans (le_add_of_nonneg_right ht),
      by linarith only [gap_tri x.1 y.1 (k+l),he,hg],hj,hc,hq⟩
  obtain ⟨o',k',l',ha,_⟩ := exists_arc (h.grid.angle.trans_le (hh.correct h.grid).1)
  exact ⟨o',k',l',ha⟩

def matrix (σ : ℝ) (M : Site L → Site L → J → ℝ) : Symbol L J :=
  toSymbol (transfer σ (fun x => M (first x) (kp x)))

theorem regular (h : Mesh L n d e α t R σ) (hp : patch α 𝜂 t M)
    (hc : ∀ k p, M k p ≠ 0 → σ^2 ≤ pairSq k p)
    (hb : 0 ≤ B) (hm : ∀ x, At d (Ball B) n 𝜙 x) :
    Regular d (budget n α σ B) n (matrix σ M) := by
  refine Tray.regular (U:=fun x => if 𝒜 x.1 then premium n*B/𝑉^2 *
      inverse σ (first x) (kp x) else 0) (fun x => ?_) (price h hb)
  split
  · exact propagate h.step_pos h.step_le h.gain h.range (fun _ => hc _ _) (hm x)
  next ha =>
    refine At.vanish (by simp [Ball]) ?_ d
    intro y hy
    have he : 𝜙 y = 0 := by by_contra hn;exact ha (nearby h hp hy hn)
    funext i
    simp only [transfer,he,Pi.zero_apply,mul_zero]

end Grove
end Moat
