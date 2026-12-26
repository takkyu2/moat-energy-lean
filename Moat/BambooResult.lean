module

public import Moat.BambooMass

/-! # A measured contact estimate including all losses of the emitting tensor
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

def margin (t B R : ℝ) := (816/t^2)*(4^4*B*R)
def loss (L : ℕ) (d t s B R Q U P M : ℝ) :=
  Yarrow.rest t ((2+3072*s)*(4^6*B*Q)+3072*s*(4^6*B*U)) (4^6*B*Q)
    (4^8*B*Q) (4^4*B*R) (M*(4^6*B*((102*d*L)^2*P)))

theorem result (hZ : Frame s Z) (hd : 0 < d) (hl : 128/(s*L) ≤ d)
    (hL : 1 ≤ s*L) (hs : S ⊆ shell L s) (hL' : 1 ≤ d*L)
    (hr : 1 < r) (hr' : r ≤ 2) (ht : 1 ≤ t) (hA : Regular d B 8 A)
    (hv : build A T = bulk V) (ho : Off S V)
    (hp : ∀ y, ∑ i, ‖T y i‖^2 ≤ P) (hp₀ : 0 ≤ P)
    (hR : raw T ≤ R) (hq : single d 𝑯 T+pair d 𝑯 T ≤ Q) (hu : single d 𝑭 T ≤ U)
    {K : Finset 𝑲} (hM : (K.card:ℝ) ≤ M) :
    ∃ Y : 𝑲 → 𝒀, (∀ x ∈ K, Y x = 0) ∧
      ∑ x, ‖lower (𝑭 x) (Y x)‖^2 ≤ r^3*Yarrow.tracesCost 𝔊 + margin t B R ∧
      ∑ x, ‖Yarrow.original 𝑯 𝔊 x-Y x‖^2 ≤ loss L d t s B R Q U P M := by
  have hb := hA.nonneg
  have hs₀ := hZ.1
  have hd₁ := hA.down.down
  have h₀ : 0 ≤ single d 𝑯 T := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    LocalTest.mass_nonneg ..
  have h₁ : 0 ≤ pair d 𝑯 T := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Guard.twice_nonneg ..
  have h₂ : fee d 𝓓 ≤ 4^4*B*R := (charge_zero hd hd₁.down.down T).trans
    (mul_le_mul_of_nonneg_left hR (by positivity))
  have h₃ : firstCost d 𝑯 𝓓 ≤ 4^6*B*Q := (weighted_mass hd hd₁ T 𝑯).trans
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h₁).trans hq) (by positivity))
  have h₄ : firstCost d 𝑭 𝓓 ≤ 4^6*B*U := (weighted_mass hd hd₁ T 𝑭).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have h₅ : pairCost d 𝑯 𝓓 ≤ 4^8*B*Q := (weighted_twice hd hA T 𝑯).trans
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h₀).trans hq) (by positivity))
  have h₆ := (diagonal hZ hd hl hL hs 𝓓).trans (add_le_add
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) (mul_le_mul_of_nonneg_left h₄ (by positivity)))
  have h₇ := price hd hL' hA hp hp₀
  simp only [field,hv] at h₂ h₃ h₅ h₆ h₇
  obtain ⟨Y,hy,hg,he⟩ := Yarrow.result (main_gram I hr S) hr.le hr' hd ht
    (contraction hr ho) h₇ K
  refine ⟨Y,hy,hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity))),
    he.trans ?_⟩
  unfold loss Yarrow.rest
  gcongr

end Bamboo
end Moat
