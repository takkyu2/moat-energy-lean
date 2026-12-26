module

public import Moat.PlateauSmooth

/-! # Uniform packet constants independent of the disk ratio
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plateau
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)

def level (Y : Finset (Site L)) := (√(Y.card:ℝ))⁻¹ * 16384

theorem front_packet (h : Window s r ε Z) (hd : 0 < d) (hd' : d ≤ s)
    (hr : 2*(r+16*s) ≤ t) :
    Patchwork.Packet d t (level 𝒴) (2*(𝒴).card) (2*16384^2) (front Z 𝒴) := by
  have hy := h.pos
  refine ⟨hd,by unfold level; positivity,by positivity,?_,?_,thin h,?_,?_⟩
  · rw [level,mul_pow,inv_pow,sq_sqrt hy.le]
    exact le_of_eq (by field_simp)
  · exact fun _ _ => div_nonneg (soften_unit _ (base_unit _) 4 _).1 (sqrt_nonneg _)
  · intro i
    rw [show front Z 𝒴 i = fun k => (√((𝒴).card:ℝ))⁻¹ * soften Z (Cloud.base 𝒴) 4 (k-i)
        from funext fun _ => div_eq_inv_mul ..]
    exact scale (regular h.frame hd hd' 𝒴 2 i) (inv_nonneg.mpr (sqrt_nonneg ((𝒴).card:ℝ)))
  · exact fun i => ⟨i,fun _ hk => (front_live h hk).2.trans hr⟩

theorem multiply {X P : ℝ} {F G : J → Site L → ℝ}
    (h : Patchwork.Packet d t X P A F) (hb : 0 < B)
    (hG : ∀ i k, 0 ≤ G i k) (hg : ∀ i, Jet.Smooth d B (fun _ => True) (G i))
    (hc : (1024*B)^2*A ≤ C) :
    Patchwork.Packet d t (1024*B*X) P C (fun i k => G i k*F i k) := by
  have hx := h.amplitude
  refine ⟨h.scale,by positivity,h.count,?_,fun i k => mul_nonneg (hG i k) (h.pos i k),
    fun k => (h.thin k).prod _,fun i => (hg i).mul (h.regular i) h.scale,?_⟩
  · rw [mul_pow,←mul_assoc,mul_comm P,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.cost (sq_nonneg _)).trans hc
  · intro i
    obtain ⟨q,hq⟩ := h.localize i
    exact ⟨q,fun _ hk => hq _ (right_ne_zero_of_mul hk)⟩

end Plateau
end Moat
