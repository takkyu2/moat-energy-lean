module

public import Moat.EscortSignal

/-! # Transport through the first test and preservation of alignment
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Escort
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
structure Clear (n i j l : I) : Prop where
  hi : n ≠ i
  hj : n ≠ j
  hl : n ≠ l

structure Scheme (i₀ i₁ i₂ i₃ i j l : I) : Prop where
  base : Palette i₀ i₁ i₂ i₃
  extra : i ≠ j
  guard : i ≠ l
  first : Clear i₀ i j l
  second : Clear i₁ i j l
  last : Clear i₂ i j l

theorem seven : Scheme (0 : Fin 7) 1 2 3 4 5 6 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide,
   ⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,
   ⟨by decide,by decide,by decide⟩⟩

omit [Nonempty I] in
theorem Clear.up (hn : Clear n i j l) (d β b : ℝ) (W : Finset (Site L))
    (f g : Site L → ℝ) (U : J → Site L → ℝ) (ha : 0 < a) (h : I) (B₀ : Site L → ℝ)
    (y : Site L) (φ : Site L → ℂ) (v : Wave (Space I (Site L))) :
    raise (privateMode d n φ) (send d β b i j l W f g U ha h B₀ y v) =
      send d β b i j l W f g U ha h B₀ y (raise (privateMode d n φ) v) :=
  send_up (Mirror.separate hn.hi _ _ _) (fun _ => Mirror.separate hn.hj _ _ _)
    (fun _ => Mirror.separate hn.hl _ _ _) β b W ha h B₀ v

omit [Nonempty I] in
theorem Clear.give (hn : Clear n i j l) (d β b : ℝ) (W : Finset (Site L))
    (f g : Site L → ℝ) (U : J → Site L → ℝ) (ha : 0 < a) (h : I) (B₀ : Site L → ℝ)
    (P : Bool → K → Site L → ℝ) (V : Site L → Bool × K → Op I (Site L)) :
    let H := send d β b i j l W f g U ha h B₀
    Sill.give d n P (carry H V) = applyTo H (Sill.give d n P V) := by
  intro H
  funext o y
  apply LinearMap.ext
  intro v
  simp only [H,Sill.give,carry,applyTo,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,
    port,hn.up]

omit [Nonempty I] in
theorem whole (hi : Clear i₀ i j l) (hj : Clear i₁ i j l)
    (d β b : ℝ) (W : Finset (Site L)) (f g : Site L → ℝ) (U : J → Site L → ℝ)
    (ha : 0 < a) (h : I) (B₀ : Site L → ℝ) (Z : Finset (Site L)) (θ t u : ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) :
    let H := send d β b i j l W f g U ha h B₀
    Beacon.whole d i₀ i₁ Z θ t u (carry H V) =
      applyTo H (Beacon.whole d i₀ i₁ Z θ t u V) := by
  dsimp only [Beacon.whole,Beacon.mainTest]
  rw [hi.give,hj.give]
  funext o y
  apply LinearMap.ext
  intro v
  simp only [applyTo,Pi.add_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add]

omit [Nonempty I] in
theorem Clear.left (hn : Clear n i j l) (d β b : ℝ) (W : Finset (Site L))
    (f g : Site L → ℝ) (U : J → Site L → ℝ) (ha : 0 < a)
    (F : Bool × K → Site L → ℝ) (P₀ : Mirror.Test I L) :
    let H := send d β b i j l W f g U ha i f
    applyTo H (Receiver.view d n F P₀) = Receiver.view d n F (fun y => H y ∘ₗ P₀ y) := by
  intro H
  funext o y
  apply LinearMap.ext
  intro v
  have hh (k : K) : quiet (port d n (groups F o) y k) (H y) :=
    send_down (Mirror.separate hn.hi _ _ _) (fun _ => Mirror.separate hn.hj _ _ _)
      (fun _ => Mirror.separate hn.hl _ _ _) (Mirror.separate hn.hi _ _ _) β b W ha
  simp only [applyTo,Receiver.view,LinearMap.comp_apply,occ_apply,map_sum,hh _ _]
  simp only [H,port,hn.up]

theorem aligned (hn : Clear n i j l) (hd : 1 < d) (hf : Receiver.disjoint F)
    (β b : ℝ) (W : Finset (Site L)) (f g : Site L → ℝ) (U : J → Site L → ℝ)
    (ha : 0 < a) (P₀ : Mirror.Test I L) (y : Site L) (v : Wave (Space I (Site L))) :
    Ray.aligned (fun o => applyTo (send d β b i j l W f g U ha i f) (Receiver.view d n F P₀) o y v) := by
  rw [hn.left]
  exact Receiver.aligned hd hf n _ y v

end Escort
end Moat
