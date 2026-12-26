module

public import Moat.WrenCore

/-! # Stability of the displaced extension under the eight translation averages
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
open Moat.Chords Moat.Shear Moat.Spectral Moat.EdgeMask Moat.Axial Moat.Aperture
open Moat.Receiver Moat.Flux Moat.Lagoon
variable {L n : ℕ} [NeZero L] {H : Type} [Fintype H]
    {k v P ζ : Site L} {o : Bool}
    {r d a A B C δ θ α ε t w s p u b R : ℝ} {Z Y W X : Finset (Site L)}
    {f g m μ : Site L → ℝ} {U : Bool → Site L → ℝ}
    {F : Bool → Label L → Site L → ℝ} {G Q : Bool → H → Site L → ℝ}
local notation "𝒴" => disk L p
local notation "𝒲" => disk L (p+16*s)
local notation "𝚫" => (2*(n:ℝ)*u)

open Quill
variable {z : Size} {η ρ Δ H₀ : ℝ}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒜" => Aperture.disk L z.p
local notation "𝒞" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => Vane.broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑬" => EdgeMask.expand Y z.t (Vane.broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (EdgeMask.expand Y z.t (Vane.broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝒛" => Sill.rest 𝜇 Tariff.band 𝑯

local notation "𝑨" => (1+z.ε)
local notation "𝑭₁" => Patchwork.couple 𝑷 𝑺
local notation "𝑳" => Patchwork.lift (2*z.α) (Furrow.constant z W) 𝑭₁
local notation "𝕎" => Tray.run 𝒳 (Receiver.fold 𝑳) 8
local notation "𝔽" => Receiver.byAxis (Label L) 𝑸
local notation "𝑩" => Patchwork.budget (2*z.α) Conduit.frameBudget
local notation "𝑫" => ((𝑩/z.t)^2*(4*(z.B*z.w))^2)

variable {J : Type} [Fintype J]

theorem shift (hx : 0 < (X.card:ℝ)) (n : ℕ) (U : Site L → J → ℝ)
    (R : J → ℝ) (P : Site L)
    (h : ∀ k, Tray.distribution X n k ≠ 0 → ∑ j, (R j-U (P+k) j)^2 ≤ A) :
    ∑ j, (R j-Tray.run X U n P j)^2 ≤ A := by
  have hp := Tray.probability hx n
  have hn := Tray.nonnegative X n
  have hr (j : J) : (R j-Tray.run X U n P j)^2 ≤
      ∑ k, Tray.distribution X n k*(R j-U (P+k) j)^2 := by
    have hh := Ray.mean_sq hn hp (fun k => R j-U (P+k) j)
    rw [Tray.expand]
    simpa only [mul_sub,sum_sub_distrib,←sum_mul,hp,one_mul] using hh
  refine (sum_le_sum fun j _ => hr j).trans ?_
  rw [sum_comm]
  refine le_trans (b:=∑ k, Tray.distribution X n k*A) (sum_le_sum fun k _ => ?_)
    (by rw [←sum_mul,hp,one_mul])
  rw [←mul_sum]
  by_cases hk : Tray.distribution X n k = 0
  · simp [hk]
  exact mul_le_mul_of_nonneg_left (h _ hk) (hn k)

variable (hs : Mesh L z) (hf : Furrow.Frames z r R W Y Z)
include hs hf

theorem front (P : Site L) : ∑ i, 𝕎 P i^2 ≤ 8 := by
  have hh : 0 ≤ 𝑨 := by linarith only [hs.eps]
  have he := shift hs.ready 8 (Receiver.fold 𝑳) (fun _ => 0) P (A:=𝑨*π) (by
    intro k _
    simpa only [zero_sub,neg_sq,Receiver.fold,Fintype.sum_prod_type]
      using (Furrow.data hs hf).bound hh (P+k))
  simp only [zero_sub,neg_sq] at he
  exact he.trans ((mul_le_mul (by linarith only [hf.receiver.small] : 𝑨 ≤ 2)
    pi_lt_four.le pi_pos.le (by norm_num)).trans (by norm_num))

theorem drift (hv : Outer z v) (hζ : height ζ ≤ z.w) :
    ∑ i, (sample 𝑷 𝑺 ζ v (ζ-v) i-𝕎 (ζ-v) i)^2 ≤ 𝑫 := by
  refine shift hs.ready 8 (Receiver.fold 𝑳) (sample 𝑷 𝑺 ζ v (ζ-v)) (ζ-v) ?_
  intro k hk
  have hp := (Furrow.data hs hf).displaced
    (Patchwork.crowded (Furrow.source hf) (Furrow.distal hs hf)) ζ (-v) (ζ-v+k)
  simp only [Receiver.fold,sample,Fintype.sum_prod_type] at hp ⊢
  refine hp.trans ?_
  have he := Patchwork.fixed_cost (Furrow.source hf) (Furrow.distal hs hf) (2*z.α)
  refine mul_le_mul he ?_ (sq_nonneg _) (sq_nonneg _)
  apply pow_le_pow_left₀
  · exact add_nonneg (add_nonneg (height_nonneg _) (height_nonneg _)) (gap_nonneg ..)
  have ht := Patchwork.shift_size ((Tray.width hs.small hk).trans hs.shift) (ζ-v)
  rw [←sub_eq_add_neg,Chords.radius,Offset.height_neg]
  linarith only [ht,hζ,(outer hs hv).2,hs.inner,hs.w_le]

end Wren
end Moat
