module

public import Moat.OliveDrift

/-! # Transferring the Fourier loss to the smoothed seed
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Olive
open Moat.Chords Moat.Spectral Moat.Pane Moat.Cloud Moat.Receiver Moat.Mirror
open Moat.LocalTest Moat.Aperture Moat.Across Moat.Guard Moat.Escort
variable {L : ℕ} [NeZero L] {Z W S : Finset (Site L)}
    {I J K E H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype E] [Fintype H]
    {V : Site L → Bool × K → Op I (Site L)}
    {f g : Site L → ℝ} {U : J → Site L → ℝ} {i j l n : I}
    {a b d β t r B : ℝ} {ha : 0 < a}
local notation "𝔸" => send d β b i j l W f g U ha i f
local notation "𝔹" => send d β b i j l W f g U ha j g
local notation "𝛘" => Roving.pad Z W r
local notation "𝑮" => Escort.price I d r t a β

open Moat.Aegis
variable {δ s a₀ c₀ b₀ : ℝ} {h₀ : 0 < a₀} {hc : 0 < c₀} {ψ : Wave (Site L)}
    {i₀ i₁ i₂ i₃ i₄ i₅ : I} {P : Bool × K → Site L → ℝ} {e : E → Site L → ℝ}
    {Q : Bool → H → Site L → ℝ} {f₀ : Site L → ℝ} {q : K → Site L}
local notation "𝑯" => main I d S
local notation "𝒘" => record I d ψ
local notation "𝑅" => ((102*δ*L)^2*Spectral.occ ψ (univ \ S))
local notation "𝔘" => Aegis.front δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝔙" => Aegis.rear δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝑻" => combine 𝔸 𝔹 𝛘 q 𝔙
local notation "𝛬" => ((2+2*(Mirror.fee I d/2)^2)/a₀)
local notation "𝕬" => applyTo 𝔸 𝔘
local notation "𝕭" => Sill.give d i₀ (groups P) (carry 𝔸 𝔙)
local notation "𝔛" => Aegis.base δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
variable {ε : ℝ}

open Moat.Dual
local notation "𝑭" => port d i₀ P
local notation "𝑮₀" => Aegis.reserve δ a₀ d s i₁ i₂ i₄ i₅ e Q S
local notation "𝒖" => start d i₃ f₀ hc
local notation "𝕮" => carry 𝔸 𝔙

open Moat.Sorrel
local notation "𝑺" => (fun y => 𝔸 y ∘ₗ 𝒖 y)
local notation "𝑷" => (fun y v => ∑ o, 𝕭 o y v)
local notation "𝑸" => (fun y v => ‖𝑷 y v‖^2 + a₀*∑ k, ‖𝕮 y k v‖^2)
local notation "𝒎" => (fun y v => a₀*‖v‖^2 + localMass (𝑭 y) v)
local notation "𝑬" => (fun y v => 𝒎 y v - 4*a₀*𝑸 y v)

open Moat.Sieve
variable {σ : Site L → ℝ}
local notation "𝑨" => filterTest σ 𝑺
local notation "𝑿" => (fun y v => ∑ k, ‖lower (𝑭 y k) (𝑺 y v) - ((2*a₀:ℝ):ℂ) • 𝕮 y k v‖^2)
local notation "𝒜" => (fun y v => ∑ k, ‖lower (𝑭 y k) (𝑨 y v) - ((2*a₀:ℝ):ℂ) • 𝕮 y k v‖^2)

section
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def tail (σ : Site L → ℝ) (u : Site L → Y) :=
  ∑ k, (1-σ k)^2*‖fourier u k‖^2

theorem tail_eq (σ : Site L → ℝ) (u : Site L → Y) :
    ∑ y, ‖smooth σ u y - u y‖^2 = tail σ u := by
  rw [←parseval,tail]
  refine sum_congr rfl fun k _ => ?_
  have he : fourier (fun y => smooth σ u y - u y) k =
      fourier (smooth σ u) k - fourier u k := by
    simp only [fourier,smul_sub,sum_sub_distrib]
  rw [he,hat_smooth,show (σ k:ℂ) • fourier u k - fourier u k =
      ((σ k - 1:ℝ):ℂ) • fourier u k by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul],
    norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sub_sq_comm]

theorem compare_tail (hσ : Sieve.Bounded σ) (v u : Site L → Y) :
    tail σ v ≤ 2*(∑ y, ‖v y - (2:ℂ) • u y‖^2) + 8*tail σ u := by
  rw [tail,tail,←parseval (fun y => v y - (2:ℂ) • u y),mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have he : fourier (fun y => v y - (2:ℂ) • u y) k =
      fourier v k - (2:ℂ) • fourier u k := by
    simp only [fourier,smul_sub,smul_sum,smul_comm (2:ℂ),sum_sub_distrib]
  rw [he]
  have hh := Escort.young zero_lt_one (fourier v k - (2:ℂ) • fourier u k) ((2:ℂ) • fourier u k)
  rw [sub_add_cancel,norm_smul,Complex.norm_ofNat] at hh
  have hp := pow_le_one₀ (sub_nonneg.mpr (hσ.unit k).2) (sub_le_self _ (hσ.unit k).1) (n:=2)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (1-σ k)),
    mul_le_mul_of_nonneg_right hp (sq_nonneg ‖fourier v k - (2:ℂ) • fourier u k‖)]
end

theorem screen (hd : 1 < d) (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) (hs : i₀ ≠ i₃)
    (hσ : Sieve.Bounded σ) (y : Site L) (v : Wave (Space I (Site L))) :
    localMass (𝑭 y) (𝑨 y v - 𝑺 y v) ≤
    3*a₀*‖𝑨 y v - 𝑺 y v‖^2 + 10^14*slack (𝑭 y) h₀ v := by
  let R := 𝑨 y - 𝑺 y
  have hr (u : Wave (Space I (Site L))) : ‖R u‖^2 ≤ 10^14*‖u‖^2 := by
    have hh (w : Site L) (v' : Wave (Space I (Site L))) : ‖𝑺 w v'‖ ≤ 1*‖v'‖ := by
      rw [one_mul];exact le_of_sq_le_sq (Olive.norm hd ht hi hl w v') (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    refine (pow_le_pow_left₀ (by positivity) (add_le_add (filter_bound hσ hh y u) (hh y u)) 2).trans ?_
    linarith only [sq_nonneg ‖u‖]
  apply transport (T:=R) hr _ _ h₀ v
  · intro k u
    simp only [R,LinearMap.sub_apply,map_sub,port,filter_apply,Sieve.smooth,map_sum,map_smul,down hn hs]
  intro k u
  simp only [R,LinearMap.sub_apply,map_sub,port,filter_apply,Sieve.smooth,map_sum,map_smul,up hn hs]

end Olive
end Moat
