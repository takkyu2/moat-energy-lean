module

public import Moat.CanonicalTrial

/-! # Supporting prices for canonical trial bounds with the finite tiling error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def target (L : ℕ) (n : ℝ) := n * volume L
def floorCost (u : Repulsion) (L : ℕ) (n : ℝ) := volume L * reduced u n
def chargeCost (u : Repulsion) (N : ℕ) (ψ : Wave (Site L)) :=
  form u ψ + 100 * N / L

def prices (u : Repulsion) (L : ℕ) [NeZero L] (n : ℝ) : Set ℝ :=
  {c | ∃ (N : ℕ) (ψ : Wave (Site L)), State u N ψ ∧ target L n < N ∧
    c = (chargeCost u N ψ - floorCost u L n) / (N - target L n)}

theorem above (hn : 0 < n) (hn' : n < 1) (hψ : State u N ψ)
    (hle : target L n ≤ N) : floorCost u L n ≤ chargeCost u N ψ := by
  have hv := volume_pos L
  have hm : mass ψ = N := hψ.mass
  have he := canonical_trial hψ.fits hψ.unit hn hn'
    ((le_div_iff₀ hv).mpr (hm.symm ▸ hle))
  rw [hm] at he
  exact (mul_le_mul_of_nonneg_left he hv.le).trans_eq (by rw [chargeCost];field_simp)

theorem lower_price (hn : 0 < n) (hn' : n < 1) : 0 ∈ lowerBounds (prices u L n) := by
  rintro _ ⟨N,ψ,hψ,hN,rfl⟩
  exact div_nonneg (sub_nonneg.mpr (above hn hn' hψ hN.le)) (sub_nonneg.mpr hN.le)

theorem exists_price (u : Repulsion) (L : ℕ) [NeZero L] (hn' : n < 1) :
    (prices u L n).Nonempty := by
  obtain ⟨ψ,hψ,_⟩ := exists_ground u L (L^2) fun _ => le_rfl
  refine ⟨_,_,ψ,hψ,?_,rfl⟩
  simpa only [target,volume,Nat.cast_pow,one_mul] using
    mul_lt_mul_of_pos_right hn' (volume_pos L)

theorem two (hψ : State u N ψ) (hφ : State u M φ) (hn : 0 < n) (hn' : n < 1)
    (hN : (N:ℝ) < target L n) (hM : target L n < M) :
    (floorCost u L n - chargeCost u N ψ) / (target L n - N) ≤
      (chargeCost u M φ - floorCost u L n) / (M - target L n) := by
  let a := (M-target L n)/(M-N:ℝ)
  let b := (target L n-N)/(M-N:ℝ)
  have h₁ := sub_pos.mpr hN
  have h₂ := sub_pos.mpr hM
  have h₃ := sub_pos.mpr (hN.trans hM)
  have ha : 0 < a := div_pos h₂ h₃
  have hb : 0 < b := div_pos h₁ h₃
  have hab : a+b=1 := by unfold a b; field_simp;ring
  have ht : a*N+b*M=target L n := by unfold a b; field_simp;ring
  let f (i : Bool) := if i then ψ else φ
  let m (i : Bool) := if i then N else M
  let q (i : Bool) := if i then a else b
  have hf : ∀ i, State u (m i) (f i) := by intro i;cases i;exact hφ;exact hψ
  have hq : ∀ i, 0 < q i := by intro i;cases i;exact hb;exact ha
  have hs : ∑ i, q i = 1 := by simpa [Fintype.sum_bool,q] using hab
  have hc : ∑ i, q i * (m i : ℝ) = target L n := by simpa [Fintype.sum_bool,q,m] using ht
  have hv := volume_pos L
  have he := mix_exact hf hq hs hn hn' (by rw [hc];exact (le_div_iff₀ hv).mpr le_rfl)
  rw [hc,Fintype.sum_bool] at he
  have hp : floorCost u L n ≤ a*chargeCost u N ψ + b*chargeCost u M φ := by
    change reduced u n ≤ (a*form u ψ + b*form u φ)/volume L +
      100*(target L n/volume L)/L at he
    refine (mul_le_mul_of_nonneg_left he hv.le).trans_eq ?_
    rw [←ht,chargeCost,chargeCost]
    field_simp
    ring
  unfold a b at hp
  rw [div_le_div_iff₀ h₁ h₂]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,le_div_iff₀ h₃] at hp
  linarith only [hp]

theorem support (hn : 0 < n) (hn' : n < 1) (hψ : State u N ψ) :
    floorCost u L n + sInf (prices u L n) * (N - target L n) ≤ chargeCost u N ψ := by
  rcases lt_trichotomy (N:ℝ) (target L n) with hl|hl|hl
  · have hh : (floorCost u L n - chargeCost u N ψ) / (target L n - N) ≤
        sInf (prices u L n) := by
      refine le_csInf (exists_price _ _ hn') ?_
      rintro _ ⟨M,φ,hφ,hM,rfl⟩
      exact two hψ hφ hn hn' hl hM
    linarith only [(div_le_iff₀ (sub_pos.mpr hl)).mp hh]
  · rw [hl,sub_self,mul_zero,add_zero]
    exact above hn hn' hψ hl.ge
  have hh := csInf_le (show BddBelow (prices u L n) from ⟨0,lower_price hn hn'⟩)
    (show (chargeCost u N ψ - floorCost u L n)/(N-target L n) ∈ prices u L n from
      ⟨_,_,hψ,hl,rfl⟩)
  linarith only [(le_div_iff₀ (sub_pos.mpr hl)).mp hh]

end Bath
end Moat
