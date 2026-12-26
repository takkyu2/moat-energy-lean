module

public import Moat.BriarBlock

/-! # All eight differences for the three cyclic permutations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Briar
open Moat.Chords Moat.Skein Moat.Tray Moat.Atlas
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J] {n : ℕ}
    {σ t d w R e B C D α u θ : ℝ}
    {k p q : Site L} {x y : Index L}
    {S : Finset (Site L)}
local notation "𝑽" => volume L

variable {κ ν τ : Index L → Site L}
    {f h : Site L → ℝ} {A : Site L → J → ℝ} {m : Site L → Site L → ℝ}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))
local notation "𝛅" => (4*(n:ℝ)*step L)


omit [NeZero L] [Fintype J] in
theorem expand (σ : ℝ) (m : Site L → Site L → ℝ) (f h : Site L → ℝ) (A : Site L → J → ℝ) :
    Flux.matrix σ m (row f h A) =
    fun x j => toSymbol (Tray.transfer σ (rail m f h A last kp kq)) x j +
      toSymbol (Tray.transfer σ (rail m f h A kp kq last)) x j +
      toSymbol (Tray.transfer σ (rail m f h A kq last kp)) x j := by
  funext x j
  simp only [Flux.matrix,Flux.vertex,rail,toSymbol,Tray.transfer,kp,kq,mul_add,Complex.ofReal_add]

theorem matrix (hd : 0 < d) (hl : step L ≤ d) (hσ : step L/d ≤ σ) (hn : 32*n*step L ≤ σ)
    (hm : SoftPair d B n m) (hf : Soft d C n f) (hh : Soft d 1 n h)
    (hA : Coeff d D n A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm' : hit n S m) (hf' : ∀ P, f P ≠ 0 → gap P 0+𝛅 ≤ R)
    (hh' : ∀ q, h q ≠ 0 → σ^2 ≤ height q^2)
    (hR : 0 < R) (hu : R ≤ 1/2) (hl' : 1 ≤ R*L)
    (he : (∑ k ∈ S, radial σ k) ≤ e*𝑽/σ) :
    Regular d (10*budget n B C D R e σ) n (Flux.matrix σ m (row f h A)) := by
  have h₀ := quota ((div_pos (step_pos L) hd).trans_le hσ) hR hu hl' he
  have hi (κ ν τ : Index L → Site L) (hk : Path κ) (hp : Path ν) (hq : Path τ)
      (hP : Path (fun z => κ z+ν z)) (hz : ∀ z, κ z+ν z+τ z = kt z)
      (hrot : ∀ z, PairLog.sumSq (κ z) (ν z) (τ z) = 𝒮 z)
      (hs : ∀ z, ∑ p, ∑ q, tax σ R S (κ (z,p,q)) (ν (z,p,q)) (τ (z,p,q)) =
        ∑ p, ∑ q, tax σ R S (z-(p+q)) p q) :
      Regular d (budget n B C D R e σ) n (toSymbol (Tray.transfer σ (rail m f h A κ ν τ))) :=
    Briar.block hd hl hσ hn hk hp hq hP hz hrot hm hf hh hA hB hC hD hm' hf' hh'
      (fun z => (hs z).trans_le (h₀ z))
  obtain ⟨_,hp,hv,hkp,hpq,hqk⟩ := paths L
  have hk := last_path L
  have h₂ := hi _ _ _ hk hp hv hkp (fun x => by simp only [last,kp,kq,kt];abel)
    (fun _ => rfl) (fun _ => rfl)
  have h₃ := hi _ _ _ hp hv hk hpq (fun x => by simp only [last,kp,kq,kt];abel)
    (fun x => by simp only [PairLog.sumSq];ring) (fun z => cycle z (tax σ R S))
  have h₄ := hi _ _ _ hv hk hp hqk (fun x => by simp only [last,kp,kq,kt];abel)
    (fun x => by simp only [PairLog.sumSq];ring) (fun z => cyclic_sum z (tax σ R S))
  rw [Briar.expand]
  exact ((h₂.add h₃).add h₄).mono (le_of_eq (by ring))

end Briar
end Moat
