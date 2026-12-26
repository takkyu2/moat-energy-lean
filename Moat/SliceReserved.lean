module

public import Moat.SliceSlots
public import Moat.SliceHead

/-! # Leaving just the row with two endpoint legs for exact repair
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
def exceptBack (Q : Site L) (A : Array4 L ℝ) :=
  face Q (both A) + face Q (bc A) + face Q (across A) + face Q (along A)
def small (Q : Site L) (A : Array4 L ℝ) := face Q A + exceptBack Q A

theorem rearrange (Q : Site L) (A : Array4 L ℝ) :
    face Q (six A) = small Q A + face Q (back A) := by
  rw [six_face,small,exceptBack];abel

theorem main (hh : 0 < h) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (ht : 0 < H) (hL : 1 ≤ H*L) (hA : cluster Q P f h C A)
    (hq : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → height q ≤ H)
    (hp : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → p ∈ s)
    (hs : (s.card:ℝ) ≤ a*𝑽) :
    Duet.second (exceptBack Q A) ≤ 24*(a*total Q A) + 2*(12800*C*H/h*radial Q f A) := by
  obtain ⟨h₁,h₂,h₃⟩ := third hp hs
  have h₄ := along_strip hh hl hc ht hL hA hq
  unfold exceptBack
  have hm := sum_bound (face Q (both A)) (face Q (bc A))
  have hn := sum_bound (face Q (both A) + face Q (bc A)) (face Q (across A))
  refine (sum_bound _ _).trans ?_
  linarith only [hm,hn,h₁,h₂,h₃,h₄,second_pos (face Q (both A))]

theorem extra (hh : 0 < h) (hu : h ≤ 1) (hl : 1 ≤ h*L) (hc : 1 ≤ C)
    (hA : cluster Q P f h C A)
    (hp : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → p ∈ s)
    (hs : (s.card:ℝ) ≤ a*𝑽) :
    Duet.second (small Q A) ≤ 16*(3*(a*total Q A)+
      2*((144*C^2*(9+8*log (1/h)))*radial Q f A)) := by
  obtain ⟨h₁,h₂,h₃⟩ := third hp hs
  have h₄ := head hh hu hl hc hA
  have h₅ := across_tip hh hu hl hc hA
  unfold small exceptBack
  rw [←add_assoc,←add_assoc,←add_assoc]
  exact (merge ..).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add h₄ h₁) h₂) h₃) h₅)
    (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))

theorem row_sub (Q : Site L) (A B : Array4 L ℝ) : row Q (A-B) = row Q A - row Q B := by
  rw [eq_sub_iff_add_eq,←row_add,sub_add_cancel]

theorem cancel (h : face Q (back A) = face Q (back B)) :
    row Q (A-B) = (face Q A + swap (face Q A)) +
      ((exceptBack Q A - small Q B) + swap (exceptBack Q A - small Q B)) := by
  rw [row_sub]
  funext p q
  simp only [row,Pi.sub_apply,Pi.add_apply,swap,rearrange,h]
  simp only [small,Pi.add_apply]
  ring

end Slice
end Moat
