module

public import Moat.Twin

/-! # Dilation of the budget and loss in the centre signal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twin
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
open Moat.Localized
variable {X : Type} [Fintype X]
    {v₀ : J → Site L → Wave (Space I (Site L))} {G : Site L → E → Space I (Site L) → ℂ}
    {κ : Site L → ℝ} {H₀ : Site L → Space I (Site L) → ℂ}
local notation "𝓚" => Cloud.K W (thick L r)
open Moat.Guard Moat.Valve
variable {F₁ : Site L → Space I (Site L) → ℂ}
    {u₀ : J → Site L → Wave (Space I (Site L))}
    {J₀ : Type} [Fintype J₀] {R₀ : Site L → J₀ → Space I (Site L) → ℂ}
variable {U : J → Site L → ℝ} {i j l h : I} {φ : Space I (Site L) → ℂ}
    {B₀ : Site L → ℝ} {v₁ : Wave (Space I (Site L))}
variable {T : Bool → Mirror.Test I L} {P₀ : Mirror.Test I L}
variable {χ : Site L → ℝ} {Z₀ : Finset (Site L)} {n : I} {τ ε : ℝ}
    {V' : Site L → Bool × K → Op I (Site L)} {e₀ : E → Site L → ℝ}
    {F₀' : Bool × K → Site L → ℝ} {A₁ A₂ : Mirror.Test I L}
variable {Q₀ : Bool → J₀ → Site L → ℝ}
local notation "𝒵" => pieces L r
open Moat.Escort
theorem budget {n V N T M : ℝ} (hn : 0 < n) (hv : 0 < V)
    (hN : N ≤ 2*n*V) (he : 0 < ε) (he' : ε ≤ 1) (hm : m ≤ ε)
    (hc : T ≤ (1+ε)*M+(ε+ε^2)*V) (hb : 4*n*M ≤ (1+2*m)*n*V+N) :
    4*n*T ≤ (1+15*ε)*n*V+N := by
  have hs : 4*n*M ≤ (1+2*ε)*n*V+N := by
    linarith only [hb,mul_le_mul_of_nonneg_right hm (show 0 ≤ n*V by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc hn.le,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+ε),
    mul_le_mul_of_nonneg_left hN he.le,
    mul_le_mul_of_nonneg_right (pow_le_of_le_one he.le he' (by decide : 2 ≠ 0))
      (by positivity : 0 ≤ n*V)]

theorem retain {n V N T T₀ P G M A₀ : ℝ} (hn : 0 < n) (hv : 0 < V)
    (hd : 1 < d) (hd' : d ≤ 2) (hN : N ≤ 2*n*V) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 0 < m) (hm' : m ≤ ε) (hD : 0 ≤ D)
    (hsm : 4*(m+β^2*m+b^2*(2*D)) ≤ ε^2)
    (hp : 0 ≤ P) (hp' : P ≤ N) (ha : 0 ≤ A₀) (ha' : A₀ ≤ m*n*V)
    (hg : G + P ≤ N) (hG : N ≤ P+m*n*V) (hM : M ≤ D*N)
    (hT₀ : 3*N ≤ 4*T₀+(1+23*m)*n*V)
    (hT : (T-T₀)^2 ≤ (P+d*A₀)*(m*n*V+β^2*G+b^2*M)) :
    3*N ≤ 4*T+(1+27*ε)*n*V := by
  have hnn : 0 ≤ n*V := by positivity
  have hd₀ := zero_lt_one.trans hd
  have h₁ : P+d*A₀ ≤ 4*n*V := by
    linarith only [hp',hN,mul_le_mul_of_nonneg_right hd' ha,ha',
      mul_le_mul_of_nonneg_right (hm'.trans he') hnn]
  have h₂ : m*n*V+β^2*G+b^2*M ≤ (m+β^2*m+b^2*(2*D))*(n*V) := by
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hg,hG] : G ≤ m*n*V) (sq_nonneg β),
      mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left hN hD)) (sq_nonneg b)]
  have h₃ : (T-T₀)^2 ≤ (ε*(n*V))^2 := by
    refine (hT.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
      ((le_of_eq (by ring :
        4*n*V*((m+β^2*m+b^2*(2*D))*(n*V)) = 4*(m+β^2*m+b^2*(2*D))*(n*V)^2)).trans
        ((mul_le_mul_of_nonneg_right hsm (sq_nonneg _)).trans_eq (mul_pow ..).symm))
  have h₅ : T₀-T ≤ ε*(n*V) :=
    le_of_sq_le_sq (by rw [sub_sq_comm];exact h₃) (by positivity)
  linarith only [hT₀,h₅,mul_le_mul_of_nonneg_right hm' hnn]

end Twin
end Moat
