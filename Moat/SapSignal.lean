module

public import Moat.SapPlateau
public import Moat.VaneSignal

/-! # The near and returning measurements use one modulated rear trial
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sap
open Moat.Chords Moat.Spectral Moat.Axial Moat.Mirror Moat.Receiver Moat.Pane
open Moat.Escort Moat.Conduit
variable {L : ℕ} [NeZero L] {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K]
    {r a b D α β d s v w : ℝ} {ψ : Wave (Site L)} {k q : Site L} {o : Bool}
    {i j l i₀ i₁ : I} {Z W : Finset (Site L)}
    {P : Bool × K → Site L → ℝ} {F : Bool → K → Site L → ℝ}
    {V V' : Site L → Bool × K → Op I (Site L)}
    {σ χ f g m : Site L → ℝ} {U : J → Site L → ℝ}

variable {H : Bool → Site L → ℝ}
    {M M' : Site L → Bool × Label L → Op I (Site L)}
    {θ t : ℝ} {X Y Z₀ : Finset (Site L)} {n : ℕ}
local notation "𝑷" => clip Z θ t
local notation "𝑭" => (fun o => Axial.list Z (H o))
local notation "𝑻" => total r i₀ i₁ 𝑷 𝑭 χ M M'
local notation "𝑼" => Sill.give r i₀ (groups 𝑷) M
local notation "𝑹" => rest r i₀ i₁ 𝑷 𝑭 χ M M'
local notation "𝑽" => (M+modulate χ center M')
local notation "𝜎" => Vane.window X n Z₀ Y W

omit [Nonempty I] in
theorem near_add (σ : Site L → ℝ) (r : ℝ) (μ e f : Site L → ℝ) (Y : Bool → Site L → ℝ)
    (A B : Bool → Mirror.Test I L) (ψ : Wave (Site L)) :
    Sieve.near σ r μ e f Y (A+B) ψ =
      Sieve.near σ r μ e f Y A ψ + Sieve.near σ r μ e f Y B ψ := by
  simp only [Sieve.near,bill,Pi.add_apply,Sill.atom_add,mul_add,add_mul,sum_add_distrib]

theorem signal (hr : 1 < r) (hz : Frame a Z)
    (hw : ∀ k, gap k 0 ≤ 2*D → χ k = 1) (hb : 0 ≤ b) (hh : 2*b+28*a ≤ D)
    (hs : ∀ k, 𝜎 k ≠ 0 → gap k 0 ≤ b) (hα : 0 < α)
    (μ g₀ f : Site L → ℝ) (S : Bool → Site L → ℝ) :
    Sieve.near 𝜎 r μ (fun x => g₀ x*f x) f S 𝑼 ψ +
      2*Receiver.line r (Vane.receive X n α Y W μ g₀ f S) 𝑽
        (groups 𝑷+𝑭) (Sill.send α Z₀ Y f) ψ =
      Sill.target 𝜎 r f 𝑻 ψ - Sieve.near 𝜎 r μ (fun x => g₀ x*f x) f S 𝑹 ψ := by
  obtain ⟨h₁,h₂⟩ := Conduit.two_equal (T:=full r i₀ i₁ 𝑷 𝑭 𝑽) (U:=𝑻)
    (σ:=𝜎) (ψ:=ψ) (r:=r) (fun _ _ _ he => coincide hr hz hw hb hh (hs _ he))
    f (fun x => g₀ x*f x) μ S
  have h₃ := Vane.signal hr hα i₀ i₁ X n Z₀ Y W μ g₀ f S 𝑷 𝑭 𝑽 ψ
  dsimp only at h₃
  rw [full] at h₁
  rw [h₁] at h₃
  rw [full,total,near_add,near_add] at h₂
  linarith only [h₃,h₂]

end Sap
end Moat
