module

public import Moat.VaneCoefficients

/-! # The differentiated reflected list is indexed by the same transverse angular sheets
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

open Moat.Compass Moat.Patchwork Moat.Receiver
variable {J H : Type} [Fintype J] [Fintype H] {M : Site L → J × H → ℝ}
    {Q : J → H → Site L → ℝ} {F : Bool → J → Site L → ℝ}
local notation "𝕊" => Sill.send (2*α) Z (disk L r) m
local notation "𝔾" => high X n (2*α) B w (disk L r) (disk L (r+16*s)) μ f
local notation "𝔄" => Patchwork.couple F (Sill.send (2*α) Z (disk L r) m)

theorem read (hz : Plateau.Window s r ε Z) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (hl : 𝕊 o j l ≠ 0) (hv : 𝔾 o j v ≠ 0) :
    jac o v ≤ jac o l + (4*(r+16*s)+4*n*u) := by
  have h₁ := (Plateau.front_live hz (Sill.live hl).2).2
  obtain ⟨p,hp,he⟩ := reached ht (right_ne_zero_of_mul hv)
  have h₂ := (Plateau.back_live (r:=r) (s:=s) (q:=j) (k:=p)
    (right_ne_zero_of_mul he)).2
  linarith only [(perturb o (-j) v).1,(perturb o l j).1,h₁,h₂,
    Sill.jac_neg o j,gap_comm j l,gap_tri v p (-j),gap_comm p v,hp]

theorem sheets_run (hd : Sheets α η t A M) (hr : Reads α η t b M Q)
    (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u) (n : ℕ) :
    Sheets α η (t+2*n*u) A (Tray.run X M n) ∧
    Reads α η (t+2*n*u) b (Tray.run X M n) Q := by
  induction n with
  | zero => simpa only [Tray.run,Nat.cast_zero,mul_zero,zero_mul,add_zero] using And.intro hd hr
  | succ n ih =>
    rw [Tray.run,Nat.cast_succ,show t+2*((n:ℝ)+1)*u = (t+2*n*u)+2*u by ring]
    exact ⟨ih.1.smooth hx ht,ih.2.smooth ht⟩

theorem lifted (hz : Plateau.Window s r ε Z)
    (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ u)
    (h : Ends (2*α) (η/4) A F 𝕊) (hd : Data (2*α) (η/4) A C t 𝔄) :
    let R := Tray.run X (Receiver.fold (lift (2*α) C 𝔄)) n
    Sheets α η (t+2*n*u) A R ∧
    Reads α η (t+2*n*u) (4*(r+16*s)+4*n*u) R (byAxis J 𝔾) :=
  sheets_run (folded (sheets hd)) (read_lift h hd
    (fun _ _ _ _ hl hv => read hz ht hl hv)) hx ht n

theorem weight (hs : Sheets α η t A M) (ha : 0 ≤ A)
    (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L)) (n : ℕ) :
    Tray.Coeff d (A*π) n (Tray.run 𝒳 M n) := by
  refine fun _ hp x => Tray.regular_run hu hu' hd hh ?_ hp n x
  intro p
  by_cases he : M p = 0
  · simp only [Tray.Ball,he,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    positivity
  obtain ⟨o,k,l,_,h⟩ := hs _ he
  exact h.trans (mul_le_of_le_one_right (by positivity) (s_range _))

end Vane
end Moat
