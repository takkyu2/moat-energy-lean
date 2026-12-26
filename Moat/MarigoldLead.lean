module

public import Moat.KelpPacket
public import Moat.OatRows

/-! # Transversality of the quartet symbol before summing its window labels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Marigold

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

open Moat.Kelp Moat.Pane Moat.Shear
variable {A : Family L} {M p₀ y : ℝ}
local notation "𝑫₀" => (36*(2*r)^2*𝑽)
local notation "𝑴" => (𝑫₀*(8*r*𝑽)*(𝑽*M))
local notation "𝑭" => (Kelp.packet a μ W F H)

local notation "𝑺" => Ribbon.Scale x₀ L (p₀^6) (1/p₀) w
local notation "𝜶" => (1/(2*C))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝑶" => packet a 𝜇 W F 𝑷
local notation "𝑻" => (16*(R*w))
local notation "𝑹" => (10*C*w)

def fee (C p : ℝ) := 2000*C+|Balsa.bound p|

theorem lead (h : 𝑺) (hp : 0 < p₀) (hp' : p₀ ≤ 1)
    (hc : 1 ≤ C) (hR : 2*C ≤ R) (ha : p₀^6 ≤ 𝜶) (hr : 16*R ≤ 1/p₀)
    (hσ : 0 < σ) (hσ' : σ ≤ w/(2*C))
    (hθ : 0 < θ) (ht : θ^2 ≤ R*w) (hd : w ≤ θ)
    (he : 𝑻 ≤ x₀^360) (hj : 3*θ ≤ x₀^360)
    (hw : w ≤ 1) (hy : 1 ≤ y^2) (ho : log (1/w) ≤ 1000*y^2)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    {j : Axial.Label L} (hv : 𝑶 K k u (m,j) ≠ 0) :
    σ ≤ height u ∧ gap k m ≤ 𝑹 ∧ height u ≤ 𝑹 ∧
      Lime.direct σ (K-(k+u)) u ≤ fee C p₀*y^2 := by
  have h₁ := hf m k u (left_ne_zero_of_mul (right_ne_zero_of_mul hv))
  have h₂ : Linen.shift 𝜇 𝑷 j (K-k) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hv)
  have h₃ := Oat.active (Fennel.law h.width hw) h.width hθ
    (le_mul_of_one_le_left h.width.le (by linarith only [hc,hR])) ht hd h₂
  have hl := mul_pos (zero_lt_one.trans_le hc) h.width
  have hu := hσ'.trans h₁.base
  refine ⟨hu,by linarith only [h₁.near,hl],by linarith only [h₁.top,hl],?_⟩
  have hu₁ : Loam.cut p₀ w u :=
    ⟨⟨fun i => ha.trans (h₁.arc i),h₁.top.trans
      (by linarith only [mul_le_mul_of_nonneg_right hr h.width.le,
        mul_le_mul_of_nonneg_right hR h.width.le,hl])⟩,
     (mul_le_mul_of_nonneg_right ha h.width.le).trans
       ((by ring : 𝜶*w = w/(2*C)).trans_le h₁.base)⟩
  rw [show K-k=K-(k+u)+u by abel] at h₃
  have hb := Oat.leading h hp hp' hσ hu hu₁ (h₃.1.trans he) (h₃.2.trans hj)
  have hh : Lime.rate w (jac o u) = 2*log (1/w)*Oat.principal C o u := by
    rw [Lime.rate,Oat.principal,max_eq_right (h₁.arc o)]
    ring
  rw [hh] at hb
  obtain ⟨h₄,h₅⟩ := Oat.positive (zero_lt_one.trans_le hc) o u
  unfold fee
  linarith only [hb,mul_le_mul_of_nonneg_right ho h₄,
    mul_le_mul_of_nonneg_left h₅ (sq_nonneg y),mul_le_mul_of_nonneg_left hy (abs_nonneg (Balsa.bound p₀))]

end Marigold
end Moat
