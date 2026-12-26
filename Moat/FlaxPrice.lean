module

public import Moat.FlaxMatch

/-! # A bound for the principal logarithm at the physical axis
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => model p w n Y
local notation "𝑯" => (w/n*𝑉)

open Moat.Quill
variable {z : Size} {i : Bool} {α δ σ D : ℝ}
local notation "𝜂" => z.gapLimit
local notation "𝑱" => Compass.jacobian z.α 𝜂 z.σ
local notation "𝑻" => z.totalWidth

theorem price {j : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (ha : 0 < α) (hh : α ≤ H) (hj : 0 < j) (he : 0 ≤ e)
    (hd : |H-j| ≤ e*α/10^9) :
    |Lime.rate w H - Lime.rate w j| ≤ e*log (1/w)/(π*j) := by
  have h := ha.trans_le hh
  have hl := log_nonneg ((one_le_div hw).mpr hw')
  have hm : |j-H|/H ≤ e := by
    rw [div_le_iff₀ h,abs_sub_comm]
    linarith only [hd,mul_le_mul_of_nonneg_left hh he,mul_nonneg he ha.le]
  have heq : Lime.rate w H-Lime.rate w j = (j-H)/H*(log (1/w)/(π*j)) := by
    unfold Lime.rate
    field_simp
  rw [heq,abs_mul,abs_div,abs_of_pos h,abs_of_nonneg (by positivity : 0 ≤ log (1/w)/(π*j))]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ log (1/w)/(π*j))).trans_eq
    (by ring)

theorem local_rate (s : Mesh L z) (hB : z.B*z.w ≤ 𝑻) (hα : 8*z.α ≤ p^6)
    (hb : 1/p ≤ z.B) (hv : Loam.cut p z.w v)
    (hh : height (P+v) ≤ z.w) (ho : jac o (P+v) ≤ z.θ/64) :
    |Lime.principal z.α z.e z.σ z.w P v - Lime.rate z.w (jac o v)| ≤
      z.e*log (1/z.w)/(π*jac o v) := by
  have h := jacobian s hB hα hb hv hh ho
  have hj := (by linarith only [hα,s.grid.angle] : 0 < p^6).trans_le (hv.1.1 o)
  exact price s.width s.tiny s.grid.angle h.1 hj s.positive h.2

theorem exchange (s : Mesh L z) (hB : z.B*z.w ≤ 𝑻) (hα : 8*z.α ≤ p^6)
    (hb : 1/p ≤ z.B) (hv : Loam.cut p z.w v)
    (hh : height (P+v) ≤ z.w) (ho : jac o (P+v) ≤ z.θ/64)
    (hp : 0 < p) (hp' : p ≤ 1) :
    Lime.left z.σ z.w P v ≤ Loam.cap p := by
  obtain ⟨hj,he⟩ := jacobian s hB hα hb hv hh ho
  have hm : Compass.transverseMin z.α v ≤ 𝑱 P := by
    have ht := Compass.min_le o v
    exact max_le hj (by linarith only [ht,(abs_le.mp he).1,(limits s).2.1,hj])
  obtain ⟨i,k,l,ha,hk⟩ := Compass.exists_arc (s.grid.angle.trans_le hj)
  have ht : 10^16*PairLog.radius z.σ v ≤ z.α^2 := by
    have h₀ : z.B*z.w ≤ z.wide := by unfold Size.wide; linarith only [s.w_le,s.width]
    have hw := hv.1.2.trans ((mul_le_mul_of_nonneg_right hb s.width.le).trans h₀)
    exact (mul_le_mul_of_nonneg_left (max_le s.wide hw) (by norm_num)).trans s.remote
  have h₁ := Lime.arc s.narrow (s.inner.trans s.tiny) s.width s.positive s.unit s.large
    s.fine s.grid.angle ht ha
  rw [hk] at h₁
  exact (h₁.trans (Lime.cover (s.grid.angle.trans_le (le_max_left _ _)) hm z.w)).trans
    (Loam.inside hp hp' s.width s.narrow s.grid.angle (by linarith only [s.angle]) hv hm)

end Flax
end Moat
