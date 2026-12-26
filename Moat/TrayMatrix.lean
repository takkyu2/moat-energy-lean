module

public import Moat.TrayOrientation

/-! # All mixed differences for the realized symmetrized three-particle kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

open Moat.Atlas
variable {ρ : Index L → Site L} {v : Index L}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))

open Moat.Shear Moat.PairLog
variable {α η e w r s : ℝ} {P k p q : Site L}
local notation "𝜂" => (e*α/10^9)

open Moat.Compass
variable {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
    {m : Site L → Site L → ℝ} {κ ν τ : Index L → Site L}
    {D₀ b₀ : ℝ}
local notation "𝕄" => Flux.collapse W Q

theorem split (σ : ℝ) (m : Site L → Site L → ℝ) (W : Site L → J × H → ℝ)
    (Q : J → H → Site L → ℝ) :
    Flux.matrix σ m (Flux.collapse W Q) =
      fun x j => block σ m W Q last kp kq x j + block σ m W Q kp kq last x j +
        block σ m W Q kq last kp x j := by
  funext x j
  simp only [Flux.matrix,Flux.vertex,block,toSymbol,transfer,route,kp,kq,mul_add,
    Complex.ofReal_add]

theorem matrix (hd : 0 < d) (hl : step L ≤ d) (hdσ : step L/d ≤ σ) (hn : 32*n*step L ≤ σ)
    (hu : σ ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/σ) ≤ 1)
    (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (ha : α ≤ 1) (hw : σ ≤ w) (ht : 10^16*w ≤ α^2)
    (hw' : Sheets α 𝜂 t D W) (hg : Compass.Grid L α 𝜂 (t+4*n*step L) r σ)
    (hq : ∀ j h q, Q j h q ≠ 0 → height q+4*n*step L ≤ w)
    (hc : ∀ k p q j h, m k p ≠ 0 → W (k+p) (j,h) ≠ 0 → Q j h q ≠ 0 →
      σ^2 ≤ PairLog.sumSq k p q)
    (hW : Coeff d B n W) (hQ : ∀ j, Coeff d C n (fun v h => Q j h v))
    (hM : SoftPair d b n m) (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    Regular d (10*offset n b B C α σ w) n (Flux.matrix σ m 𝕄) := by
  have hσ := (div_pos (step_pos L) hd).trans_le hdσ
  have h₀ := total_gate hσ hu he he' he₀ hs hm hg.angle ha hw ht
  have h₁ (κ ν τ : Index L → Site L) (hk : Path κ) (hp : Path ν) (hv : Path τ)
      (hr : Path (fun y => κ y+ν y))
      (hrot : ∀ x, PairLog.sumSq (κ x) (ν x) (τ x) = 𝒮 x)
      (hz : ∀ z, ∑ p, ∑ q, amount α 𝜂 σ w (κ (z,p,q)) (ν (z,p,q)) (τ (z,p,q)) =
        ∑ p, ∑ q, amount α 𝜂 σ w (z-(p+q)) p q) :
      Regular d (offset n b B C α σ w) n (block σ m W Q κ ν τ) :=
    Tray.convert hd hl hdσ hn (on_route hc hrot) hb hB hC
      (active_rail hw' hg hq hW hQ hM hC hk hp hv hr) hrot
      (fun z => (hz z).trans_le (h₀ z))
  obtain ⟨_,hp,hv,hkp,hpq,hqk⟩ := paths L
  have hk := last_path L
  have h₂ := h₁ _ _ _ hk hp hv hkp (fun _ => rfl) (fun _ => rfl)
  have h₃ := h₁ _ _ _ hp hv hk hpq (fun x => by simp only [PairLog.sumSq];ring)
    (fun z => cycle z (amount α 𝜂 σ w))
  have h₄ := h₁ _ _ _ hv hk hp hqk (fun x => by simp only [PairLog.sumSq];ring)
    (fun z => cyclic_sum z (amount α 𝜂 σ w))
  rw [Tray.split]
  exact ((h₂.add h₃).add h₄).mono (le_of_eq (by ring))

end Tray
end Moat
