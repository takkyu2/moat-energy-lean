module

public import Moat.SliceInverse

/-! # The two types of rows that integrate the high leg near a tip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
open Chords
def axis (f : Site L → ℝ) (k _ _ _ : Site L) := f k
def radial (Q : Site L) (f : Site L → ℝ) (A : Array4 L ℝ) := cost Q (axis f) A

def cluster (Q P : Site L) (f : Site L → ℝ) (h C : ℝ) (A : Array4 L ℝ) :=
  ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 →
    h ≤ f k ∧ f k ≤ 1 ∧ gap (k-P) 0 ≤ C*f k

theorem head (hh : 0 < h) (hu : h ≤ 1) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (hA : cluster Q P f h C A) :
    Duet.second (face Q A) ≤ (144*C^2*(9+8*log (1/h))) * radial Q f A := by
  apply face_weight
  intro p q
  let s := univ.filter fun k => A k (rest Q k p q) p q ≠ 0
  have he (k) (hk : k ∈ s) := hA k (rest Q k p q) p q
    (by unfold rest;abel) (mem_filter.mp hk).2
  refine ⟨s,?_,ball hh hu hl hc he⟩
  intro k hk
  have hm : k ∈ s := mem_filter.mpr ⟨mem_univ _,hk⟩
  exact ⟨hm,(hh.trans_le (he _ hm).1).ne'⟩

theorem across_tip (hh : 0 < h) (hu : h ≤ 1) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (hA : cluster Q P f h C A) :
    Duet.second (face Q (along A)) ≤ (144*C^2*(9+8*log (1/h))) * radial Q f A := by
  have hh' : cluster Q P f h C (along A) :=
    fun k l p q ht => hA k p q l (by rw [←ht];abel)
  have he : radial Q f (along A) = radial Q f A := by
    change cost Q (bc (cd (axis f))) (bc (cd A)) = _
    rw [cost_bc,cost_cd];rfl
  rw [←he]; exact head hh hu hl hc hh'

theorem along_strip (hh : 0 < h) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (ht : 0 < H) (hL : 1 ≤ H*L) (hA : cluster Q P f h C A)
    (hq : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → height q ≤ H) :
    Duet.second (face Q (along A)) ≤ 12800*C*H/h * radial Q f A := by
  have he : cost Q (axis f) (along A) = radial Q f A := by
    change cost Q (bc (cd (axis f))) (bc (cd A)) = _
    rw [cost_bc,cost_cd];rfl
  rw [←he]
  apply face_weight
  intro p q
  let s := univ.filter fun k => A k p q (rest Q k p q) ≠ 0
  have hx (k) (hk : k ∈ s) : h ≤ f k ∧ f k ≤ 1 ∧ gap (k-P) 0 ≤ C*f k ∧
      height (Q-p-q-k) ≤ H := by
    have hy : k+p+q+rest Q k p q = Q := by unfold rest;abel
    obtain ⟨h₁,h₂,h₃⟩ := hA k p q _ hy (mem_filter.mp hk).2
    exact ⟨h₁,h₂,h₃,hq k p q _ hy (mem_filter.mp hk).2⟩
  refine ⟨s,?_,strip (P:=Q-p-q) hh hl hc ht hL hx⟩
  intro k hk
  have hm : k ∈ s := mem_filter.mpr ⟨mem_univ _,hk⟩
  exact ⟨hm,(hh.trans_le (hx _ hm).1).ne'⟩

end Slice
end Moat
