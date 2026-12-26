module

public import Moat.FennelResult

/-! # A common region for the averaged and limiting trimer corrections
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cumin
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o i : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

local notation "𝒦" => (k+u+v)
local notation "𝓕" => (Dahlia.model b h o W Y)

local notation "𝓜" => (Fennel.prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.Fennel Moat.PairLog
variable {s : ℝ} {U V : Site L → Site L → Site L → E}
local notation "𝑱₀" => (24*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))
local notation "𝑽₀" => (2*C*w)

structure Near (C w : ℝ) (K k u : 𝑲) : Prop where
  center : gap k K ≤ 24*C*w
  lower : w/(2*C) ≤ height u
  upper : height u ≤ 2*C*w

theorem of_mean (hC : 1 ≤ C) (hw : 0 < w) (hd : δ ≤ 1)
    (hW : Frame (δ*w) W)
    (hf : ∀ m, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hh : Fennel.mean W F K k u ≠ 0) : Near C w K k u := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hv := Axial.live hW (div_ne_zero_iff.mp (left_ne_zero_of_mul hm)).1
  have h := hf m (right_ne_zero_of_mul hm)
  refine ⟨?_,h.base,by linarith only [h.top]⟩
  linarith only [hv,h.near,gap_comm K m,gap_tri k m K,hw,
    mul_le_of_le_one_left hw.le hd,le_mul_of_one_le_left hw.le hC]

theorem of_sample (h : Dill.Tame C β) (hw : 0 < w)
    (hh : Dill.sample w β o i (k-K) u ≠ 0) : Near C w K k u := by
  have hf := Dill.radial h hw hh
  have he := gap_shift (k-K) 0 K
  rw [sub_add_cancel,zero_add] at he
  have hc := h.pos
  refine ⟨by linarith only [he,Dill.short h hw hh,mul_pos hc hw],
    ?_,by linarith only [hf.2,mul_pos hc hw]⟩
  exact (div_le_div_of_nonneg_left hw.le hc (by linarith only [hc])).trans hf.1

omit [NeZero L] in
theorem floor (hc : 0 < C) (hw : 0 < w) (h : Near C w K k u) (σ : ℝ) (v : 𝑲) :
    propagator σ k u v ≤ (2*C/w)^2 := by
  have hp := pow_le_pow_left₀ (by positivity) h.lower 2
  have hh := le_max_right (σ^2) (sumSq k u v)
  have he : (w/(2*C))^2 ≤ max (σ^2) (sumSq k u v) := by
    unfold sumSq at *
    linarith only [hh,hp,sq_nonneg (height k),sq_nonneg (height v)]
  rw [propagator,←one_div]
  exact (one_div_le_one_div_of_le (by positivity) he).trans_eq (by
    rw [one_div,←inv_pow,inv_div])

end Cumin
end Moat
