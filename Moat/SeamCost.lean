module

public import Moat.SeamTest
public import Moat.WingTest

/-! # Controlling the change of the aperture by particles outside the four tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}


structure Scales (L N : ℕ) (δ d h : ℝ) : Prop where
  delta : 0 < δ
  start : 32*δ ≤ d
  small : d ≤ 1/1000000000000
  low : 0 < h
  narrow : h ≤ 16*δ^2
  fine : 1 ≤ h*L
  budget : 1000000*d*h*volume L ≤ N
  count : (N:ℝ) ≤ d^2*volume L

variable {D : ℝ}

omit [NeZero L] in
theorem Scales.pos (hs : Scales L N δ d h) : 0 < d := by linarith only [hs.delta,hs.start]
omit [NeZero L] in
theorem Scales.sq (hs : Scales L N δ d h) : h ≤ d^2 := by
  linarith only [hs.narrow,pow_le_pow_left₀ (by have := hs.delta;positivity) hs.start 2,sq_nonneg δ]
omit [NeZero L] in
theorem Scales.lt (hs : Scales L N δ d h) : d^2 ≤ d := by
  linarith only [mul_le_mul_of_nonneg_right hs.small hs.pos.le,hs.pos]
omit [NeZero L] in
theorem Scales.grid (hs : Scales L N δ d h) : 1 ≤ d^2*L :=
  hs.fine.trans (mul_le_mul_of_nonneg_right hs.sq (Nat.cast_nonneg _))

theorem Scales.rim (hs : Scales L N δ d h) (ha : d ≤ D) (hb : D ≤ 64*d)
    (hk : k ∈ edges L (16*δ^2) h) : innerCut L D h k = innerCut L d h k := by
  have hp := hs.pos
  have he := edges_subset L _ _ hk
  simp only [innerCut,cut,ite_eq_left he,near]
  rcases tips hs.delta hs.start (by linarith only [hs.small]) hs.narrow hk with hm|hm
  · rw [shade_core hp hm,shade_core (hp.trans_le ha) (hm.trans ha)]
  rw [shade_off hp (by linarith only [hs.small,hm.2] : 2*d ≤ |s k.2|),
    shade_off (hp.trans_le ha) (by linarith only [hs.small,hb,hm.2] : 2*D ≤ |s k.2|)]

theorem Scales.area (hs : Scales L N δ d h) (ha : d ≤ D) (hb : D ≤ 64*d) :
    8*Spectral.area (innerCut L D h) ≤ N := by
  have hv := volume_pos L
  have hh := hs.low
  have hx := inner_area (hs.pos.trans_le ha) (by linarith only [hs.small,hb]) hh
    (hs.sq.trans (hs.lt.trans ha)) hs.fine
  have := hs.pos
  linarith only [hx,hs.budget,mul_le_mul_of_nonneg_right hb (show 0 ≤ h*volume L by positivity),
    show 0 < d*h*volume L by positivity]

def missed (ψ : Wave (Site L)) (N : ℕ) (δ h : ℝ) := √(escaped ψ N δ h * (5*N))

theorem change (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (ha : d ≤ D) (hb : D ≤ 64*d) :
    |measurement ψ T D h - measurement ψ T d h| ≤ missed ψ N δ h := by
  let f := innerCut L D h
  let g := innerCut L d h
  have hi := inner_unit L D h
  have hg := inner_unit L d h
  have h₁ : Spectral.mass ψ (f-g) ≤ escaped ψ N δ h :=
    le_sub_iff_add_le.mpr <| charge_complement hψ hi hg (fun _ hk => hs.rim ha hb hk)
  have h₂ : 2*area (f+g) + Spectral.mass ψ (f+g) ≤ 5*N := by
    linarith only [hs.area ha hb,hs.area le_rfl (by linarith only [hs.pos]),
      area_plus f g,mass_plus ψ f g,hi.mass_le hψ,hg.mass_le hψ]
  have hh := (P_bound hψ.unit hm (f-g) (f+g)).trans (sqrt_le_sqrt (mul_le_mul h₁ h₂
    (add_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (Spectral.mass_nonneg ..))
      (escaped_nonneg hψ δ h)))
  rw [P_sub,P_add_right,P_add_right,P_swap ψ T g f,
    add_comm (Record.P ψ T f g) (Record.P ψ T g g),add_sub_add_right_eq_sub] at hh
  exact hh

theorem toll_mono (ψ : Wave (Site L)) (N : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : D ≤ 64*d) :
    toll ψ N D h ≤ 8*toll ψ N d h := by
  have he : √D ≤ 8*√d := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt hd.le];linarith only [hD]⟩
  unfold toll
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ cost ψ h by unfold cost;positivity),
    show 0 ≤ √(kinetic ψ*N)/h by positivity]

theorem parallel (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (hc : strong ψ T d) :
    |measurement ψ T d h| ≤ missed ψ N δ h + 32000*toll ψ N d h + 36*cost ψ (d^2) := by
  have ha : d ≤ 64*d := by linarith only [hs.pos]
  have hf := change hψ hm hs ha le_rfl
  have he := Opposite.radial hψ hm (hs.pos.trans_le ha) (by linarith only [hs.small])
    hs.low hs.sq (hs.lt.trans ha) hs.fine
  have hg := P_shell hψ hm (sq_pos_of_pos hs.pos) (by linarith only [hs.lt,hs.small]) hs.grid hs.count
  rw [←expanded hs.pos hc] at hg
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp he,abs_le.mp hg,
    toll_mono ψ N hs.pos hs.low le_rfl]

end Seam
end Moat
