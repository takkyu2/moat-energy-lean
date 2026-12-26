module

public import Moat.FurrowLaw
public import Moat.FurrowApplied

/-! # Direct cost of the supplemental field using the iterated law
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜑" => ratio (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝜆" => Vane.radial (Cloud.part L z.u) 8 (2*z.σ)

open Moat.Patchwork
variable {v R : ℝ}
local notation "𝑬" => expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑨" => (1+z.ε)

open Moat.Mirror Moat.Axial Moat.Receiver
variable {I H : Type} [Fintype I] [Fintype H] [Nonempty I]
    {a c g₀ r h K Y₀ β₀ : ℝ} {ψ : Wave (Site L)} {Q : Bool → H → Site L → ℝ}
    {f₀ : Site L → ℝ} {i j l i₀ j₀ l₀ : I} {h₀ : 0 < g₀} {hc : 0 < c}
local notation "𝑉" => volume L
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀
local notation "𝑪" => Axial.clip W (z.θ/32) z.h₀
local notation "𝖊" => shield W z β
local notation "𝔘" => Aegis.front z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔙" => Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔕" => Sill.give r i₀ (probe W z)
    (Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc)

local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒈" => (fun k : Site L => Tariff.band k * Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2) k)

variable {V : Site L → Bool × Axial.Label L → Op I (Site L)}
local notation "𝔽" => Receiver.byAxis (Axial.Label L) (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)))

local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) (constant z W) (Patchwork.couple (Axial.mask W Y (z.θ/32) z.t)
      (Sill.send (2*z.α) Z (Aperture.disk L z.p) (EdgeMask.expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))))))) 8
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))

variable {τ h' E G κ : ℝ} {N n₀ j₁ m₁ : ℕ}
local notation "𝒯" => Trellis.Widths L h' z.u τ (z.B*z.w/4) (3*z.σ) z.t j₁ n₀ m₁
local notation "𝓚" => Trellis.charge L N j₁ n₀ m₁ (2*z.α) (1+z.ε) Conduit.frameBudget κ E z.t
    h' z.u τ (z.B*z.w/4) (3*z.σ) (kinetic ψ)

def direct (L N : ℕ) (z : Size) (r D b : ℝ) :=
  4*r*D*(b*volume L) + normal z b * (4000000^2*D*N)

theorem direct_cost (hs : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hr : 1 < r) (hψ : State .hard N ψ)
    {U : Bool → Mirror.Test I L} (hi : ∀ o y, idle r (U o y)) (hd : 0 ≤ D)
    (hu : ∀ o y x, ‖U o y x‖^2 ≤ D*‖x‖^2)
    (hb : 0 ≤ b) (hβ : β₀ ≤ b*volume L)
    (he : ∀ o, area (𝑯 o : Site L → ℝ) ≤ β₀) :
    |Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 U ψ| ≤ √(direct L N z r D b * kinetic ψ) := by
  have hv := volume_pos L
  have hr₀ := zero_lt_one.trans hr
  have hi₁ (o y x) : ‖U o y x‖ ≤ √D*‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hd]
    exact hu o y x
  have hf := far_unit 𝒳 8 (3*z.α) (z.B*z.w/2)
  have hf' (k : Site L) : |𝑭 k| ≤ 1 := by rw [abs_of_nonneg (hf k).1];exact (hf k).2
  have hm : Spectral.mass ψ 𝒈 ≤ kinetic ψ := by
    rw [kinetic_eq]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((Screen.unit_sq (hf k).1 (hf k).2).trans (hf k).2)
  have hb₀ := Beacon.rough hr hψ.unit hi₁ (fun o => (he o).trans hβ)
  have hb₁ := normal_cost hs hb hβ he
  have hu₀ := (Vane.values hz hs.ready hs.small 8).1
  have hl := Sieve.first_near hu₀ hr hf' hi hi₁ (Tray.nonnegative 𝒳 8)
    (Tray.probability hs.ready 8) 𝒈 𝑯 ψ
  have hn : 0 ≤ normal z b := by
    have := hs.width
    have := hs.grid.angle
    have := hs.move
    unfold normal
    positivity
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  refine hl.trans (mul_le_mul ?_ hm (Spectral.mass_nonneg ..) (by unfold direct;positivity))
  rw [Ray.budget,direct]
  refine add_le_add ?_ (mul_le_mul hb₁ ?_ (mul_nonneg (sq_nonneg _) (Spectral.mass_nonneg ..)) hn)
  · refine (mul_le_mul_of_nonneg_left hb₀ (by positivity : 0 ≤ r/𝑉)).trans_eq ?_
    rw [sq_sqrt hd]
    field_simp
  rw [mul_pow,sq_sqrt hd]
  exact mul_le_mul_of_nonneg_left (hf.mass_le hψ) (by positivity)

end Furrow
end Moat
