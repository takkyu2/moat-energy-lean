module

public import Moat.GinkgoMove
public import Moat.ReceiverModes

/-! # Exact normalization when a created low momentum moves into a packet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linen
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z k m l v u q t : Site L} {r a d : ℝ}
    {Z W : Finset (Site L)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 900000

open Moat.Mirror
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
    {i : I} {f g μ : Site L → ℝ} {P : J → Site L → ℝ}
local notation "𝑿" => Wave (Space I (Site L))

def unitLeg (r : ℝ) (i : I) (l : 𝑲) :=
  privateMode r i (fun y => conj (plane l y))

theorem packet_mode (r : ℝ) (i : I) (f : 𝑲 → ℝ) (x : 𝑲) (p : Space I 𝑲) :
    privateMode r i (packet f x) p =
      ∑ l, ((f l:ℂ)*plane l x)*unitLeg r i l p := by
  simp only [unitLeg,privateMode,Color.paint]
  split_ifs <;> simp [packet,Finset.sum_div,mul_div_assoc]

theorem up (r : ℝ) (i : I) (f : 𝑲 → ℝ) (x : 𝑲) (U : 𝑿) :
    raise (privateMode r i (packet f x)) U =
      ∑ l, (((f l:ℂ)*conj (plane l x))) • raise (unitLeg r i l) U := by
  simp only [raise_apply,packet_mode,map_sum,map_mul,Complex.conj_ofReal,
    sum_smul,smul_sum,smul_smul]
  exact sum_comm

theorem product (k l x : 𝑲) :
    (2:ℂ)*conj (plane k x)*conj (plane l x) =
    ((2/(L:ℝ):ℝ):ℂ)*conj (plane (k+l) x) := by
  simp only [plane,phase_comm _ x,phase_add,map_div₀,map_mul,map_natCast,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  ring

theorem frequency (r : ℝ) (i : I) (f : 𝑲 → ℝ) (U : 𝑲 → 𝑿) (k : 𝑲) :
    (2:ℂ) • fourier (fun x => raise (privateMode r i (packet f x)) (U x)) k =
      ((2/(L:ℝ):ℝ):ℂ) • ∑ l, (f l:ℂ) •
        raise (unitLeg r i l) (fourier U (k+l)) := by
  simp only [fourier,up,map_sum,map_smul,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => ?_
  simp only [smul_smul]
  congr 1
  linear_combination (f l:ℂ)*product k l x

end Linen
end Moat
