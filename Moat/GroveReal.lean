module

public import Moat.GroveMatrix
public import Moat.StemSignal
public import Moat.RecordSignal

/-! # Exact plane-wave realization of a transverse pair coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
  {a b d t r B C D σ α R e : ℝ} {ψ : Wave (Site L)} {S : Finset (Site L)}
  {P k p q : Site L} {V : J → Mirror.Test I L}
  {A : Symbol L J} {F : Site L → Site L → Wave (Space I (Site L))}
  {U : Input L J (Wave (Space I (Site L)))}
local notation "𝑉" => volume L
local notation "𝑯" => Aegis.main I r S

open Moat.Record
variable {G : ℝ} {M : Site L → Site L → J → ℝ}
  {f : Site L → ℝ} {H : J → Site L → ℝ}
local notation "𝑼" => Stem.input r V ψ

def output (σ : ℝ) (M : Site L → Site L → J → ℝ)
    (U : Input L J (Wave (Space I (Site L)))) (k p : Site L) :=
  ∑ j, ((g (momentum k)*inverse σ k p*M k p j/L:ℝ):ℂ) • fourier (fun y => U y j) (k+p)

omit [Fintype I] [Nonempty I] in
theorem built (σ : ℝ) (M : Site L → Site L → J → ℝ)
    (U : Input L J (Wave (Space I (Site L)))) :
    build (matrix σ M) U = pad (output σ M U) := by
  funext x
  simp only [Skein.build,matrix,Tray.toSymbol,transfer,Skein.pad,output,smul_sum,
    smul_smul,Skein.first,Tray.kp,sub_add_cancel]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  rw [plane,phase_comm x.2.2 0,zero_phase,map_div₀,map_one,Complex.conj_natCast,volume]
  push_cast
  ring

omit [Fintype I] [Nonempty I] in
theorem outside (σ : ℝ) (U : Input L J (Wave (Space I (Site L))))
    (hM : ∀ k p, M k p ≠ 0 → p ∉ S) :
    ∀ k p, output σ M U k p ≠ 0 → p ∉ S := by
  intro k p h
  exact hM k p (fun he => h (by simp [output,he]))

def ratio (σ : ℝ) (k p : Site L) := height k^2 * inverse σ k p

omit [Nonempty I] in
theorem term (σ r : ℝ) (M : Site L → Site L → J → ℝ) (V : J → Mirror.Test I L)
    (ψ : Wave (Site L)) (k p : Site L) :
    (⟪output σ M (Stem.input r V ψ) k p,
      (g (momentum k):ℂ) • record I r (mode p (mode k ψ))⟫_ℂ).re =
    ∑ j, ratio σ k p * M k p j * Spectral.atom ψ (tag r (V j)) k p := by
  simp only [output,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    sum_inner,Complex.re_sum,inner_smul_right,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Stem.plane_pair,ratio,height,sq_abs]
  unfold Stem.input
  ring

omit [Nonempty I] in
theorem realize (σ r : ℝ) (M : Site L → Site L → J → ℝ) (V : J → Mirror.Test I L)
    (ψ : Wave (Site L)) :
    Skein.direct r (output σ M (Stem.input r V ψ)) ψ =
      ∑ k, ∑ p, ∑ j, ratio σ k p * M k p j * Spectral.atom ψ (tag r (V j)) k p := by
  simp only [Skein.direct,term]

end Grove
end Moat
