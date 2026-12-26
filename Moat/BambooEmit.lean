module

public import Moat.BambooResult
public import Moat.NettlePair
public import Moat.SkeinSplit

/-! # The inverse Fourier transform of the kinetic weight on the retained trimer
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bamboo
open Moat.Cloud Moat.Pane Moat.Chords Moat.Spectral Moat.Aperture
variable {L : ℕ} [NeZero L] {a b d r s : ℝ} {X E I : Type} [Fintype X]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z S : Finset (Site L)} {k x y : Site L}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000

open Moat.Mirror Moat.Aegis
local notation "𝑯" => main I r S
local notation "𝑭" => main I r (∅ : Finset 𝑲)
local notation "𝑿" => Space I 𝑲
local notation "𝒀" => Wave 𝑿

open Moat.Skein
variable {V : Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝓥" => (two (render (bulk V)))

variable {J : Type} [Fintype J] {B C t P Q R U M : ℝ}
    {A : Symbol L J} {T : Input L J (Wave (Space I (Site L)))}
local notation "𝓓" => field A T
local notation "𝔊" => render (bulk V)

theorem emitted (h : Off S V) (r : ℝ) :
    Nettle.response S (combined (main I r S) 0 V) =
      Yarrow.original (main I r S) (render (bulk (shiftV V))) := by
  funext x
  have he (k : 𝑲) :
      ((g (momentum k)*high S k:ℝ):ℂ) • combined (main I r S) 0 V k =
      combined (main I r S) 0 (shiftV V) k := by
    by_cases hk : k ∈ S
    · have hz (p q) : V k p q = 0 := by_contra fun hn => (h _ _ _ hn).1 hk
      simp only [shiftV,combined,Pi.zero_apply,sumPut,hz,smul_zero,map_zero,sum_const_zero,
        zero_add]
    simpa only [high,ite_eq_right hk,mul_one,show shiftF (0 : 𝑲 → 𝑲 → 𝒀) = 0 by
        funext k p;rw [shiftF,Pi.zero_apply,Pi.zero_apply,smul_zero]] using
      (shifted (main I r S) 0 V k).symm
  simp only [Nettle.response,he]
  change synth (combined (main I r S) 0 (shiftV V)) x = _
  rw [←synth_physical]
  have hz : Skein.one (render (pad (0 : 𝑲 → 𝑲 → 𝒀))) x = 0 := by
    funext y
    simp only [Skein.one,render_one,Pi.zero_apply,smul_zero,sum_const_zero]
  rw [physical,hz]
  rfl

omit [NeZero L] [Fintype I] in
theorem live (h : Off S V) : Off S (shiftV V) := by
  intro k p q hv
  exact h k p q (fun hh => hv (by simp [shiftV,hh]))

end Bamboo
end Moat
