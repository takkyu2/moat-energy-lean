module

public import Moat.SaffronPath
public import Moat.FennelOutput
public import Moat.VerbenaDispersion

/-! # Four momentum paths and their complementary three-leg sums
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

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
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
def second (x : 𝑿) := x.2.1
def third (x : 𝑿) := x.2.2.1
def fourth (x : 𝑿) := x.2.2.2
def Good (ρ : 𝑿 → 𝑲) := Path 𝑬 ρ ∧ Path 𝑬 (fun x => x.1-ρ x)

open Moat.Verbena (Step Out)
open Moat.Skein (Short)

theorem last_good (L : ℕ) [NeZero L] : Good (last (L:=L)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro w v
    simp only [last,Prod.fst_sub,Prod.snd_sub]
    abel
  swap
  · intro w v
    simp only [last,Prod.fst_sub,Prod.snd_sub]
    abel
  all_goals
    rintro ⟨k,p,q,u⟩ h
    simp only [Step,Out,Skein.Step,Skein.Out,show (0 : Skein.Index L) = (0,0,0) from rfl,
      show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
    rcases h with ⟨hk,rfl,rfl,rfl⟩|⟨rfl,⟨hp,rfl,rfl⟩|⟨rfl,⟨hq,rfl⟩|⟨rfl,hu⟩⟩⟩ <;>
      simp [last,Short, *]

theorem second_good (L : ℕ) [NeZero L] : Good (second (L:=L)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro w v
    rfl
  swap
  · intro w v
    simp only [second,Prod.fst_sub,Prod.snd_sub]
    abel
  all_goals
    rintro ⟨k,p,q,u⟩ h
    simp only [Step,Out,Skein.Step,Skein.Out,show (0 : Skein.Index L) = (0,0,0) from rfl,
      show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
    rcases h with ⟨hk,rfl,rfl,rfl⟩|⟨rfl,⟨hp,rfl,rfl⟩|⟨rfl,⟨hq,rfl⟩|⟨rfl,hu⟩⟩⟩ <;>
      simp [second,Short, *]

theorem third_good (L : ℕ) [NeZero L] : Good (third (L:=L)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro w v
    rfl
  swap
  · intro w v
    simp only [third,Prod.fst_sub,Prod.snd_sub]
    abel
  all_goals
    rintro ⟨k,p,q,u⟩ h
    simp only [Step,Out,Skein.Step,Skein.Out,show (0 : Skein.Index L) = (0,0,0) from rfl,
      show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
    rcases h with ⟨hk,rfl,rfl,rfl⟩|⟨rfl,⟨hp,rfl,rfl⟩|⟨rfl,⟨hq,rfl⟩|⟨rfl,hu⟩⟩⟩ <;>
      simp [third,Short, *]

theorem fourth_good (L : ℕ) [NeZero L] : Good (fourth (L:=L)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro w v
    rfl
  swap
  · intro w v
    simp only [fourth,Prod.fst_sub,Prod.snd_sub]
    abel
  all_goals
    rintro ⟨k,p,q,u⟩ h
    simp only [Step,Out,Skein.Step,Skein.Out,show (0 : Skein.Index L) = (0,0,0) from rfl,
      show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
    rcases h with ⟨hk,rfl,rfl,rfl⟩|⟨rfl,⟨hp,rfl,rfl⟩|⟨rfl,⟨hq,rfl⟩|⟨rfl,hu⟩⟩⟩ <;>
      simp [fourth,Short, *]

end Kelp
end Moat
