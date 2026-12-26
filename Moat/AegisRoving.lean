module

public import Moat.AegisList
public import Moat.RovingBound

/-! # Shifted creation with the extended spatial guard
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Cloud Moat.Pane Moat.Mirror Moat.Spectral Moat.Receiver Moat.LocalTest
variable {L : ℕ} [NeZero L] {S : Finset (Site L)}
  {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {i o j l m n : I} {a b c r d s θ t u : ℝ} {ψ : Wave (Site L)}
  {P : Bool × K → Site L → ℝ} {Q : Bool → J → Site L → ℝ}
  {e : E → Site L → ℝ} {f : Site L → ℝ}
  {G : Site L → Space I (Site L) → ℂ}
local notation "𝑉" => volume L

variable [Nonempty I] {ha : 0 < a} {hc : 0 < c}
local notation "𝒟" => reserve d a r s o j m n e Q S
local notation "𝒫" => port r i P
local notation "𝑯" => main I r S
local notation "𝑸" => twin r m n S
local notation "𝔼" => extra r o j s e (bothAxes Q)


open Moat.Dual
variable {β : ℝ} {B : Bool → K → Site L → ℝ}
local notation "𝔘" => front d r s i o j l m n P e Q f S ha hc
local notation "𝔙" => rear d r s i o j l m n P e Q f S ha hc

open Moat.Guard
variable {r₀ : ℝ}
local notation "𝒵" => pieces L r₀
local notation "𝑾" => Roving.grid 𝒵 Q
local notation "𝔜" => rear d r s i o j l m n P e 𝑾 f S ha hc
local notation "𝕮" => (Axial.fee 1/s^2+Mirror.fee I r*b/a)

theorem shifted (hr : 1 < r) (hs : 0 < s) (h : Frame r₀ 𝒵)
    (hR : Axial.extent 1*r₀ ≤ 1/2) (hl : 1 ≤ r₀*L) (hn : Axial.Narrow r₀ (bothAxes Q))
    (hb : 0 ≤ b) (hq : ∀ o, ∑ j, area (Q o j) ≤ b*volume L)
    (hf : Mirror.fee I r*(area f/volume L) ≤ c)
    (x y : Site L) (v : Wave (Space I (Site L))) :
    (‖brick 𝒵 x y‖^4)^2*(∑ k, ‖Roving.outgoing r j Q 𝔜 x y k v‖^2) ≤ 𝕮*‖v‖^2 := by
  let D := reserve d a r s o j m n e 𝑾 S y
  have hp := Mirror.fee_pos I hr
  have ht : 0 ≤ Axial.fee 1 := by norm_num [Axial.fee,Axial.extent]
  have hi : Guard.Included (scaled s (port r j (bothAxes 𝑾) y)) D :=
    fun w => (Guard.right _ _ w).trans (Guard.left _ _ w)
  have hu : ‖start r l f hc y v‖^2 ≤ ‖v‖^2 := by
    simpa only [one_mul] using Receiver.seed_bound hr l hc hf y v
  rw [Fintype.sum_prod_type,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  let G := port r i P y
  let w := start r l f hc y v
  refine (sum_le_sum (fun k _ => Roving.raised hr h hR hl hn hq j k.1 x y
    (arm G D ha k w))).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (protected_sum ha hs hi G w) ht).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left (Receiver.limited G D ha w) (by positivity)).trans_eq (by ring))

theorem unshifted (hr : 1 < r) (hs : 0 < s) (h : Frame r₀ 𝒵)
    (hR : Axial.extent 1*r₀ ≤ 1/2) (hl : 1 ≤ r₀*L) (hn : Axial.Narrow r₀ (bothAxes Q))
    (hb : 0 ≤ b) (hq : ∀ o, ∑ j, area (Q o j) ≤ b*volume L)
    (hf : Mirror.fee I r*(area f/volume L) ≤ c)
    (y : Site L) (v : Wave (Space I (Site L))) :
    (∑ k, ‖Relay.privateList r j (byAxis K Q) 𝔜 y k v‖^2) ≤ 𝕮*‖v‖^2 := by
  have he := shifted (d:=d) (i:=i) (o:=o) (j:=j) (l:=l) (m:=m) (n:=n) (S:=S) (ha:=ha) (hc:=hc)
    (P:=P) (e:=e) hr hs h hR hl hn hb hq hf y y v
  simp only [Valve.brick_self h.pos,norm_one,one_pow,one_mul] at he
  exact he

end Aegis
end Moat
