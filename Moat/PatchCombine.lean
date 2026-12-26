module

public import Moat.PatchCenter
public import Moat.FringeUniform

/-! # A single central replacement estimate with independently chosen outer averaging radius
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}
variable {K a b : ℝ} {j m : ℕ}

def charge (L N : ℕ) (ke D U V h E d a : ℝ) (j m n : ℕ) :=
  D*√(volume L)*h*(1+E/d)*√N + 8*(D*√(volume L))*((2+E/d*√j)*√ke) +
    U*(a/d)*√(volume L)*(√m*√ke) + V*√(volume L)*(√n*√ke)

def farCost (α B : ℝ) := 256*gain α*budget α B
def edgeCost (α A : ℝ) := 16*gain α*√(A*π)

variable (hu : ∀ o, Packet d r X P B (u o)) (hw : ∀ o, Packet d r Y Q B (w o))
    (he : Ends α η A u w) (hK : 1 ≤ K) (hdr : d ≤ r) (hr : r ≤ K^2*d) (hd : d ≤ 1/100)
    (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E) (hh : 0 < h) (hl : 1 ≤ h*L)
include hu hw he hK hdr hr hd hm hE hn hh hl

theorem replace (hψ : State .hard N ψ) (hA : 0 ≤ A) (hj : 4^j*h = d)
    (ha : h ≤ a) (ha' : a ≤ d) (hea : E ≤ a) (hT : 3 ≤ 4^m*d)
    {c : Site L → ℝ} {n : ℕ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1)
    (hc₁ : ∀ k, height k ≤ d → c k = 1) (hc₂ : ∀ k, c k ≠ 0 → height k ≤ 4^n*d) :
    |Spectral.level (bundle ψ M (source (couple u w))) d -
      bill (bundle ψ M (target α (slope d X Y) a (couple u w))) (rank c c)| ≤
      charge L N (kinetic ψ) (total α B K) (farCost α B) (edgeCost α A) h E d a j m n := by
  have hd₀ := (hu false).scale
  have hp := div_nonneg (budget_pos α (hu false).nonneg) hd₀.le
  have ha₀ : a ≤ 1/20 := by linarith
  have h₁ := center hu hw he hK hdr hr hd hm hE hn hh hl hψ hj.le
  rw [hj,Spectral.level,rect_bundle_sub] at h₁
  have hdw := paired hu hw he
  have h₂ := outer hdw (crowded hu hw) hp (fixed_cost hu hw α)
    hψ hm hE hn hh hl ha ha₀ hea ha' hT
  rw [Spectral.level,rect_bundle_sub,abs_sub_comm] at h₂
  have hg := gain_pos α
  have h₃ := trim_series (target_sym α (slope d X Y) a (couple u w) M ψ)
    hd₀ (by positivity : 0 ≤ 2*gain α*√(A*π)*√(volume L)) hc hc₁ hc₂
    (fun _ hx => target_charge hdw ha ha₀ hh hl (ha'.trans hx) hψ hm hE hn hea hA)
  rw [Spectral.level,abs_sub_comm] at h₃
  unfold Spectral.level charge farCost edgeCost
  refine (abs_sub_le _ (rect (bundle ψ M (target α (slope d X Y) a (couple u w)))
    (shell L d) (shell L d)) _).trans (add_le_add ?_ (h₃.trans_eq (by ring)))
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (h₂.trans_eq (by ring)))

end Patchwork
end Moat
