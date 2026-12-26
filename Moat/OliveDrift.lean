module

public import Moat.OliveWeight
public import Moat.SorrelResult
public import Moat.ValveSeed

/-! # Translation of the protected seed through any packet of a disjoint color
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


theorem raise_seed {X : Type} [Fintype X] {p q : X → ℂ}
    (hc : 0 < c₀) (hp : overlap p q = 0) (v : Wave X) :
    raise p (Record.seed q hc v) = Record.seed q hc (raise p v) := by
  have hh (w : Wave X) : raise p (lower q w) = lower q (raise p w) := by
    rw [lower_raise,Record.orth_rev hp,zero_smul,add_zero]
  simp only [Record.seed,LocalTest.test,LinearMap.comp_apply,hh,
    Valve.raise_resolve _ hc (fun _ => hp)]

omit [Nonempty I] in
theorem down (hn : Clear i₀ i j l) (hs : i₀ ≠ i₃) (y : Site L)
    (φ : Site L → ℂ) (v : Wave (Space I (Site L))) :
    lower (privateMode d i₀ φ) (𝑺 y v) = 𝑺 y (lower (privateMode d i₀ φ) v) := by
  have hh : quiet (privateMode d i₀ φ) (𝔸 y) :=
    send_down (Mirror.separate hn.hi _ _ _) (fun _ => Mirror.separate hn.hj _ _ _)
      (fun _ => Mirror.separate hn.hl _ _ _) (Mirror.separate hn.hi _ _ _) β b W ha
  simp only [LinearMap.comp_apply,hh _,start,Record.seed_free hc (Mirror.separate hs _ _ _)]

omit [Nonempty I] in
theorem up (hn : Clear i₀ i j l) (hs : i₀ ≠ i₃) (y : Site L)
    (φ : Site L → ℂ) (v : Wave (Space I (Site L))) :
    raise (privateMode d i₀ φ) (𝑺 y v) = 𝑺 y (raise (privateMode d i₀ φ) v) := by
  simp only [LinearMap.comp_apply,hn.up,start,raise_seed hc (Mirror.separate hs _ _ _)]

theorem norm (hd : 1 < d) (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (y : Site L) (v : Wave (Space I (Site L))) :
    ‖𝑺 y v‖^2 ≤ ‖v‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (send_bound hi hl d β b W f g U ha y _) 2).trans
    (Record.seed_bound (seed_size hd ht i₃ y) hc v)

theorem drift (hd : 1 < d) (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) (hs : i₀ ≠ i₃)
    (x y z : Site L) (v : Wave (Space I (Site L))) :
    localMass (𝑭 z) (𝑺 x v - 𝑺 y v) ≤
    3*a₀*‖𝑺 x v - 𝑺 y v‖^2 + 4*slack (𝑭 z) h₀ v := by
  let R := 𝑺 x - 𝑺 y
  have hr (u : Wave (Space I (Site L))) : ‖R u‖^2 ≤ 4*‖u‖^2 := by
    have hh (w : Site L) : ‖𝑺 w u‖^2 ≤ ‖u‖^2 := Olive.norm hd ht hi hl w u
    rw [show R u = 𝑺 x u - 𝑺 y u from rfl,sub_eq_add_neg]
    have he := Escort.young zero_lt_one (𝑺 x u) (-(𝑺 y u))
    rw [norm_neg] at he
    linarith only [he,hh x,hh y]
  apply transport (T:=R) hr _ _ h₀ v
  · intro k u
    simp only [R,LinearMap.sub_apply,map_sub,port,down hn hs]
  intro k u
  simp only [R,LinearMap.sub_apply,map_sub,port,up hn hs]

end Olive
end Moat
