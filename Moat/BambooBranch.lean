module

public import Moat.SkeinMode
public import Moat.Sieve

/-! # Fourier equality of the vacuum and full channels off the omitted set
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

theorem transform (f : 𝑲 → ℝ) (k z : 𝑲) :
    ∑ y, conj (plane k y)*packet f y z = (f k:ℂ)*conj (plane k z) := by
  simp only [packet,mul_sum]
  rw [sum_comm]
  have hh (y p : 𝑲) : conj (plane k y)*((f p:ℂ)*plane p y*conj (plane p z)) =
      plane p y * conj (plane k y) * ((f p:ℂ)*conj (plane p z)) := by ring
  simp only [hh,←sum_mul,plane_orth']
  simp

omit [NeZero L] in
theorem piece (I : Type) [Fintype I] (r : ℝ) (b : Bool) (f : 𝑲 → ℂ) (z : Space I 𝑲) :
    branch I r b f z = f z.2.2 * branch I r b (fun _ => (1:ℂ)) z := by
  simp only [branch,Color.paint]
  split_ifs <;> ring

theorem outside (r : ℝ) (hk : k ∉ S) (z : 𝑿) :
    ∑ y, conj (plane k y) * main I r ∅ y z = ∑ y, conj (plane k y) * main I r S y z := by
  have hb (f : 𝑲 → ℝ) : ∑ y, conj (plane k y)*branch I r false (packet f y) z =
      ((f k:ℂ)*conj (plane k z.2.2))*branch I r false (fun _ => (1:ℂ)) z := by
    simp_rw [piece I r false (packet f _),←mul_assoc,←sum_mul,transform]
  have he : Aegis.sign ∅ k = Aegis.sign S k := by simp [Aegis.sign,hk]
  simp only [main,echo,half,Guard.scale,Pi.add_apply,
    mul_left_comm (conj (plane k _)) ((1/2:ℝ):ℂ),mul_add,←mul_sum,sum_add_distrib,hb,he]

theorem agree (r : ℝ) (hk : k ∉ S) (u : 𝒀) :
    fourier (fun y => lower (main I r ∅ y) u) k =
    fourier (fun y => lower (main I r S y) u) k := by
  simp only [fourier,lower_apply,smul_sum,smul_smul]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  simp only [←sum_smul,outside r hk]

end Bamboo
end Moat
