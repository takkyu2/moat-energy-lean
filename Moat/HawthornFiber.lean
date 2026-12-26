module

public import Moat.HawthornColumn

/-! # Sparse differentiated trimer estimates in arbitrary cyclic coordinates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hawthorn
open Moat.Chords Moat.Shear Moat.Spectral Moat.Pane Moat.Atlas
open Moat.Saffron
open Moat.Tray (Sq Ball)
open Moat.Skein (Index Step last)
open Moat.PairLog (propagator sumSq)
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 6000

variable {x y : Index L} {ρ χ ν : Index L → Site L}
local notation "𝑿" => (Cloud.part L t)
local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝜇" => Fennel.kernel L w
local notation "𝑺" => (edges L (16*e^2) h)
local notation "𝑩" => (R*w)
local notation "𝛎" => (Dahlia.density w)
local notation "𝒜" => (1/(2*C))
local notation "𝒟" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑺₀" => (fun y : Index L => sumSq (last y) (Tray.kp y) (Tray.kq y))
local notation "𝑷" => (fun y : Index L => propagator σ (last y) (Tray.kp y) (Tray.kq y))
local notation "𝒄" => (fun y : Index L => g (momentum (last y))/𝑽 * 𝑷 y)
local notation "𝑿₀" => (𝑲 × 𝑲)

local notation "𝒉" => (√(Dahlia.density w z))
local notation "𝒵" => (Dill.total 𝒬)
local notation "𝜆" => (11000000/(w^2*𝑽))
local notation "𝒢" => Fennel.penalty C R
local notation "𝖂" => ((1/𝒵/𝒉)^2 * (4^8 * ((4^12*C^2)*𝜆^2)))

local notation "𝔎" => (gain C R δ / 𝑽^2)
local notation "𝓧" => (Fennel.cap L w (gain C R δ / 𝑽^2))
local notation "𝓡" => (10*C)
local notation "𝒑" => Saffron.Path Step
local notation "𝓩" => Fennel.nearby 𝑺 𝑩 θ o

local notation "𝔅" => (packet 𝑺 𝑩 θ o w 𝜇 𝒬 𝒟)
local notation "𝖕" => (fun y => 𝔅 (ρ y) (χ y) (ν y) (z,m))

local notation "𝔃" => (fun y => 𝒄 y*𝖕 y)

local notation "𝓊" => (Fennel.quota (10*C) (gain C R δ)*w)

theorem reindex {I J : Type} [Fintype I] [Fintype J] {A : I → J → ℂ}
    (s : I ≃ I) (h : Chive.Bound (fun v => A (s v)) B) :
    Chive.Bound A B := by
  refine ⟨h.1,?_⟩
  intro E _ _ v
  rw [←Equiv.sum_comp s (fun y => ‖∑ i, A y i • v i‖^2)]
  exact h.2 E v

theorem fiber (hC : 0 < C) (hw : 0 < w) (hx : 2*(𝓡*w) ≤ 1/2) (hx' : 1 ≤ 𝓡*w*L)
    {A : 𝑿₀ → 𝑿₀ → ℝ} (h : ∀ y i, allow C w R δ K y.1 y.2 i (A y i)) :
    Chive.Bound (fun y i => (A y i : ℂ)) 𝓊 := by
  have hv := volume_pos L
  have hh : 0 ≤ 𝔎 := div_nonneg (gain_pos ..) (sq_nonneg _)
  refine (Fennel.fiber (K:=K) (A:=fun y i => (A y i:ℂ)) hw (by positivity) hx hx' hh
    (fun k u z m hf => ?_)).mono (le_of_eq ?_)
  · have he := h (k,u) (z,m) (by simpa only [ne_eq,Complex.ofReal_eq_zero] using hf)
    refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using he.2.2.2
  unfold Fennel.quota
  field_simp

theorem route (hb : Dill.Tame C β) (hR : 2*C ≤ R) (hw : 0 < w) (hw' : w ≤ 1)
    (hθ : 0 < θ) (he : 0 ≤ e) (ht : 10*e ≤ θ) (hl : h ≤ e^2) (hl' : h ≤ 𝑩)
    (h₀ : 2*θ ≤ 𝒜/4) (h₁ : θ^2 ≤ 𝑩)
    (hσ : 0 < σ) (hσ' : σ ≤ w) (hw₀ : σ ≤ w/(2*C)) (hp : 32*8*step L ≤ σ)
    (hf : ∀ m k u, 𝒟 m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hρ : 𝒑 ρ) (hχ : 𝒑 χ) (hν : 𝒑 (fun y => χ y+ν y))
    (hE : ∀ y, 𝑺₀ y = sumSq (ρ y) (χ y) (ν y)) (hT : ∀ y, y.1 = ρ y + (χ y+ν y))
    (hd : 0 < d) (hs : step L ≤ d) (hs' : step L/d ≤ σ)
    (hh : 64 ≤ d*(w/100*L)) (ht₀ : 0 < t) (ht₁ : t ≤ 1) (hm : 64 ≤ d*(t*L))
    (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (hx : 2*(𝓡*w) ≤ 1/2) (hx' : 1 ≤ 𝓡*w*L)
    (hsum : ∀ K : 𝑲, ∃ E : 𝑿₀ ≃ 𝑿₀,
      ∀ y, ρ (K,E y) = y.1 ∧ χ (K,E y) = y.2) :
    Chive.Control Step d 𝓊 8 (fun y i => ((𝒄 y * 𝔅 (ρ y) (χ y) (ν y) i : ℝ) : ℂ)) := by
  refine Saffron.columns (P:=fun y i => allow C w R δ y.1 (ρ y) (χ y) i) ?_ ?_
  · rintro x ⟨z,m⟩
    exact column hb hR hw hw' hθ he ht hl hl' h₀ h₁ hσ hσ' hw₀ hp hf hρ hχ hν hE hT hd hs hs' hh ht₀ ht₁ hm hδ hW x
  intro K A hA
  obtain ⟨E,he⟩ := hsum K
  refine reindex E (fiber (K:=K) (A:=fun y => A (E y)) hb.pos hw hx hx' ?_)
  intro y i
  simpa only [(he y).1,(he y).2] using hA (E y) i

end Hawthorn
end Moat
