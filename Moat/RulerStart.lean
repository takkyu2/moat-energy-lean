module

public import Moat.RulerClimb
public import Moat.RulerNumber
public import Moat.RulerFees
public import Moat.ConduitPrice
public import Moat.AxialFocus

/-! # Refining the first radial interval to the kinetic scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
local notation "𝒓" => (1+𝒆)
local notation "𝒄" => (𝒏*y^(-20:ℤ))
local notation "𝒂₀" => (𝒏*y^(-32:ℤ))
local notation "𝒃₁" => (y^(-100:ℤ))
local notation "𝜷" => (y^(20:ℤ))
local notation "𝜷₀" => (y^(24:ℤ))
local notation "𝑩" => (y^(100:ℤ))
local notation "𝒘₁" => (x^800*y^(-3000:ℤ))
local notation "𝑫" => (y^(-10000:ℤ)/x^400)
local notation "𝑮" => (y^(200:ℤ))
local notation "𝑲" => (y^(10:ℤ))
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))
variable {a h : ℝ} {j n : ℕ}
local notation "𝒲" => Trellis.Widths L h 𝒖 𝝉 𝒂 (3*𝛔) 𝒔 j n 𝑱
local notation "𝑻" => (4^n*𝝉)
local notation "𝑪" => Conduit.frameBudget
local notation "𝑯" => (2*𝛂)
local notation "𝒢" => (4*(Axial.fee 1/𝒕₁^2+𝑭*𝒃₀/𝒏))
namespace Base
variable (s : Base L x y)
include s

theorem start_width (hl : -log x ≤ y^2) :
    ∃ (j : ℕ) (h : ℝ), 1 ≤ j ∧ (j:ℝ)+1 ≤ y^5 ∧ 𝒎 ≤ h ∧ h ≤ 4*𝒎 ∧ 4^j*h = 𝝉 := by
  have hh := (s.C 4).mul s.energy
  have ht := s.inner_radius
  obtain ⟨j,hj,hj',he,hf⟩ := s.climb hl hh.pos (hh.le ht)
    ((ht.mul (s.axis.pow 2000)).le hh)
  have hp : 0 < (4:ℝ)^j := by positivity
  refine ⟨j,𝝉/4^j,hj,hj', (le_div_iff₀ hp).mpr ?_,
    (div_le_iff₀ hp).mpr ?_,mul_div_cancel₀ _ hp.ne'⟩
  · linarith only [hf]
  linarith only [he]

theorem initial {h : ℝ} (hm : 𝒎 ≤ h) (hu : h ≤ 4*𝒎) :
    Range s h 0 1200 0 2 :=
  s.energy.weaken hm hu ((s.C 4).mul s.energy)

theorem align (hl : -log x ≤ y^2) :
    ∃ (j n : ℕ) (h : ℝ), 1 ≤ j ∧ (j:ℝ)+1 ≤ y^5 ∧ 1 ≤ n ∧ (n:ℝ)+1 ≤ y^5 ∧
      𝒎 ≤ h ∧ h ≤ 4*𝒎 ∧ Trellis.Widths L h 𝒖 𝝉 𝒂 (3*𝛔) 𝒔 j n 𝑱 ∧
      4^n*𝝉 ≤ 4*(4*𝒂) := by
  obtain ⟨j,h,hj,hj',hm,hu,hτ⟩ := s.start_width hl
  obtain ⟨n,hn,hn',w,he⟩ := s.telescope hl
  have hh := s.initial hm hu
  exact ⟨j,n,h,hj,hj',hn,hn',hm,hu,⟨hh.pos,s.unit.le (hh.mul s.box_bound),hh.le s.shift,
    w.drift,hτ,w.core,w.thin,w.fine,w.narrow,w.central,w.edge,w.outer⟩,he⟩

theorem depth_bound (hj : 1 ≤ j) (hk : (j:ℝ)+1 ≤ y^5) :
    Range s (j:ℝ) 0 0 0 5 :=
  s.unit.weaken (by exact_mod_cast hj) (by linarith only [hk]) (s.log_base.pow 5)

end Base

namespace Particles
variable {s : Base L x y} (q : Particles s N)
include q

theorem bound_of_start [NeZero L] {ψ : Wave (Site L)} (hm : 𝒎 ≤ h)
    (he : kinetic ψ ≤ x^4000*𝑽) : Patchwork.bound N ψ h 𝜈 := by
  have hh := s.energy.pos.trans_le hm
  have hp : kinetic ψ/h^2 ≤ N := by
    rw [div_le_iff₀ (by positivity : 0 < h^2),mul_comm]
    exact (he.trans q.energy_count).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.energy.pos.le hm 2) (by positivity))
  unfold Patchwork.bound
  rw [s.nu_sq]
  linarith only [q.above,hp]

end Particles

end Ruler
end Moat
