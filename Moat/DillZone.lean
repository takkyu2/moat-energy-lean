module

public import Moat.DillSelect
public import Moat.DillBlend

/-! # Physical separation and radial bounds after joint smoothing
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

local notation "𝒟" => (blend X n (raw C w θ β o m))
local notation "𝒮" => (sample w β o (Hyssop.sign o ζ))

structure Zone (C w θ : ℝ) (o : Bool) (m k u : 𝑲) : Prop where
  center : chosen C w θ o m
  near : gap k m ≤ 9*(C*w)
  lower : w/(16*C) ≤ height k
  upper : height k ≤ 10*(C*w)
  tip : jac o k ≤ 2*θ
  base : w/(2*C) ≤ height u
  top : height u ≤ 2*(C*w)
  arc : ∀ j, 1/(2*C) ≤ jac j u

theorem zone (hL : 4 ∣ L) (hs : Scale x L α B w) (h : Tame C β)
    (hc : C ≤ 1/x) (hw : C*w ≤ 1) (hθ : θ ≤ x^360) (ht : 9*(C*w) ≤ θ)
    (hh : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hr : ∀ i ∈ X, gap i 0 ≤ r) (hd : 𝛥 ≤ w/(16*C))
    (hp : 𝒟 k u ≠ 0) : Zone C w θ o m k u := by
  obtain ⟨l,j,hl,hj,hp⟩ := active hr hp
  have hh' := high hL hs h hc hw hθ hh hp
  obtain ⟨hm,hp⟩ := used hp
  have hc' := h.pos
  have hw' := hs.width
  have hu : w ≤ C*w := le_mul_of_one_le_left hw'.le h.one
  have h₁ : w/(16*C) ≤ w := div_le_self hw'.le (by linarith only [h.one])
  have h₂ : w/(16*C) ≤ 1/(2*C) := by
    field_simp
    linarith only [hu,hw]
  have he : gap l m ≤ 8*(C*w) := by
    have ha := gap_shift (l-m) 0 m
    rw [sub_add_cancel,zero_add] at ha
    linarith only [ha,short h hs.width hp]
  have hk : gap k m ≤ 9*(C*w) := by
    linarith only [he,hl,hd,h₁,hu,gap_comm k l,gap_tri k l m]
  have hf := radial h hs.width hp
  refine ⟨hm,hk,?_,?_,?_,?_,?_,?_⟩
  · have he' : w/(8*C) = 2*(w/(16*C)) := by ring
    linarith only [change_g l k,hl,hd,he',hh']
  · linarith only [hk,change_g k m,h₁,hu,hm.1]
  · linarith only [hk,(perturb o m k).1,ht,hm.2]
  · have hh₁ : w/C = 16*(w/(16*C)) := by ring
    have hh₂ : w/(2*C) = 8*(w/(16*C)) := by ring
    linarith only [hh₁,hh₂,hf.1,hj,hd,change_g j u,gap_nonneg j u]
  · linarith only [hf.2,change_g u j,hj,gap_comm u j,hd,h₁,hu]
  intro i
  have he' : 1/C = 2*(1/(2*C)) := by ring
  linarith only [he',remote h hp i,h₂,hj,hd,(perturb i u j).1]

end Dill
end Moat
