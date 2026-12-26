module

public import Moat.MeadowCross

/-! # The crossed caps are invisible to the small total-momentum window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Meadow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


theorem apart (hu : 0 < u) (hu' : u ≤ 1/16) (ht : 0 < t) (ht' : t ≤ 1/16)
    (hh : h ≤ 1/4) (hs : 18*s ≤ 1/4) (hk : k ∈ shell L h)
    (hp : gap (k+q) 0 ≤ 18*s) : near u k * near t (turn L q) = 0 := by
  by_contra hn
  have h₁ : |Chords.s k.2| ≤ 2*u := le_of_not_gt fun he =>
    left_ne_zero_of_mul hn (shade_off hu he.le)
  have h₂ : |Chords.s (turn L q).2| ≤ 2*t := le_of_not_gt fun he =>
    right_ne_zero_of_mul hn (shade_off ht he.le)
  have hx := EdgeMask.axial_cos (q:=k) (η:=1/2) (d:=h) (mem_shell.mp hk)
    (by linarith) (by linarith) le_rfl
  have hy : gap (turn L q+turn L k) 0 ≤ 18*s := by
    change gap (Shear.turn true (q+k)) (Shear.turn true 0) ≤ _
    rwa [Shear.turn_gap,add_comm q]
  have ha := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) ((Fan.opposite_bound hy).trans
    (by linarith only [hs,ht',h₂] : 18*s+|Chords.s (turn L q).2| ≤ 1/2)) 2
  rw [sq_abs] at ha hb
  change Chords.s k.1^2 ≤ _ at hb
  linarith only [ha,hb,cs k.1]

theorem vanish (p : Caps L N δ d A h) (hc : Bridge.Centered ψ T s) (hs : 18*s ≤ 1/4) :
    P ψ T (innerCut L (8*d) h) 𝑌 = 0 := by
  unfold P bill
  refine sum_eq_zero fun k _ => sum_eq_zero fun q _ => ?_
  by_cases ha : Spectral.atom ψ T k q = 0
  · rw [ha,mul_zero]
  rw [rank,←Reed.turn_cap,Function.comp_apply,innerCut,innerCut,cut,cut]
  split
  · rename_i hk
    split
    · rw [apart (by linarith only [p.toScales.pos]) (by linarith only [p.small])
        p.toScales.pos (by linarith only [p.small]) (by linarith only [p.depth,p.small])
        hs hk (hc k q ha),zero_mul]
    simp
  simp

theorem mixed (p : Caps L N δ d A h) (hψ : State .hard N ψ) (hu : Screen.Limited T 16)
    (hc : Bridge.Centered ψ T s) (hs : 18*s ≤ 1/4) :
    |Bridge.mixed ψ T (8*d) d h| ≤ 16*charge ψ N δ A h := by
  have hd : d ≤ 8*d := by linarith only [p.toScales.pos]
  have hx := move p hψ (hu.solo (by norm_num)) hd p.wide le_rfl (hd.trans p.wide)
  have he := vanish p hc hs
  rw [Screen.P_divided (by norm_num : (0:ℝ) < 16)] at he
  unfold Bridge.mixed at hx ⊢
  rw [Screen.P_divided (by norm_num : (0:ℝ) < 16),abs_le]
  constructor <;> linarith only [he,abs_le.mp hx]

end Meadow
end Moat
