module

public import Moat.FluxSource

/-! # Scalar tensor giving all three cyclic terms in the kinetic coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

def rail (m : Site L → Site L → ℝ) (M : Site L → Site L → J → ℝ)
    (k p q : Site L) (j : J) := m k p * M (k+p) q j

def vertex (m : Site L → Site L → ℝ) (M : Site L → Site L → J → ℝ)
    (k p q : Site L) (j : J) := rail m M k p q j+rail m M p q k j+rail m M q k p j

def matrix (σ : ℝ) (m : Site L → Site L → ℝ)
    (M : Site L → Site L → J → ℝ) : Skein.Symbol L J :=
  fun x j => ((g (momentum (Skein.last x))/𝑉 *
    PairLog.propagator σ (Skein.last x) x.2.1 x.2.2 *
    vertex m M (Skein.last x) x.2.1 x.2.2 j : ℝ):ℂ)

theorem emit (m : Site L → Site L → ℝ) (M : Site L → Site L → J → ℝ)
    (T : Skein.Input L J E) (k p q ζ : Site L) (hh : k+p+q = ζ) :
    outgoing m (source M T) k p q =
      ∑ j, (rail m M k p q j : ℂ) • modes T ζ j := by
  simp only [outgoing,source,hh,smul_sum,smul_smul,rail,Complex.ofReal_mul]

theorem received (m : Site L → Site L → ℝ) (M : Site L → Site L → J → ℝ)
    (T : Skein.Input L J E) (k p q ζ : Site L) (hh : k+p+q = ζ) :
    PairLog.triple (outgoing m (source M T)) k p q =
      ∑ j, (vertex m M k p q j : ℂ) • modes T ζ j := by
  rw [PairLog.triple,emit m M T k p q ζ hh,emit m M T p q k ζ (by rw [←hh]; abel),
    emit m M T q k p ζ (by rw [←hh]; abel)]
  simp only [vertex,Complex.ofReal_add,add_smul,sum_add_distrib]

theorem built (σ : ℝ) (m : Site L → Site L → ℝ) (M : Site L → Site L → J → ℝ)
    (T : Skein.Input L J E) :
    Skein.build (matrix σ m M) T =
      Skein.bulk (PairLog.coefficient σ (outgoing m (source M T))) := by
  funext x
  rw [Skein.bulk,PairLog.coefficient,received _ _ _ _ _ _ x.1 (by abel)]
  simp only [Skein.build,matrix,Skein.last,modes,smul_sum,smul_smul,Complex.ofReal_mul]

end Flux
end Moat
