module

public import Moat.HazelScale

/-! # The projected pair symbol preserves uniform difference estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))

open Moat.Tray Moat.Atlas
variable {x y : Index L} {n : ℕ}
local notation "𝒔" => Tray.dispersion (L:=L) first
local notation "𝒕" => Tray.dispersion (L:=L) kp
local notation "𝒟" => (fun z : Index L => den w (𝒔 z) (𝒕 z))


def mix (w : ℝ) (H : J → Site L → ℝ) (x : Index L) (j : J) :=
  let s := 𝒔 x
  let t := 𝒕 x
  H j (first x) + ((-1)*(t*t*(den w s t)⁻¹*H j (first x)) +
    (s*t*(den w s t)⁻¹*H j (kp x)))

def increment (n : ℕ) := 4^n*(4^n*(1024*allowance (Tray.constant n) n))
def multiplier (n : ℕ) := 2+8*(4^n*increment n)

theorem multiplier_pos (n : ℕ) : 0 < multiplier n := by
  have := allowance_pos (by unfold Tray.constant;positivity : 0 ≤ Tray.constant n) n
  unfold multiplier increment
  positivity

theorem quotients (hd : 0 < d) (hs : step L ≤ d) (hw : step L/d ≤ w)
    (ht : 32*n*step L ≤ w) (x : Index L) :
    At d (Sq (increment n)) n (fun y => 𝒕 y*𝒕 y*(𝒟 y)⁻¹) x ∧
    At d (Sq (increment n)) n (fun y => 𝒔 y*𝒕 y*(𝒟 y)⁻¹) x := by
  obtain ⟨h₁,h₂,h₃⟩ := smooth hd hs hw ht x
  have hx := den_pos ((div_pos (step_pos L) hd).trans_le hw) (𝒔 x) (𝒕 x)
  constructor
  · exact ((h₂.times h₂).times h₃).sq_up (le_of_eq (by unfold increment;field_simp;ring))
  exact ((h₁.times h₂).times h₃).sq_up (le_of_eq (by unfold increment;field_simp;ring))

theorem mix_bound (hd : 0 < d) (hs : step L ≤ d) (hw : step L/d ≤ w)
    (ht : 32*n*step L ≤ w) (hH : Coeff d B n (fun k i => H i k)) (x : Index L) :
    At d (Ball (multiplier n*B)) n (mix w H) x := by
  obtain ⟨h₁,h₂⟩ := quotients hd hs hw ht x
  have ha := hH _ (first_path L) x
  have hb := hH _ (paths L).2.1 x
  have hc := ((h₁.factor ha).scale_vector (-1)).add (h₂.factor hb) (fun _ _ => ball_add)
  exact (ha.add hc (fun _ _ => ball_add)).ball_up (le_of_eq (by unfold multiplier;ring))

def entries (w : ℝ) (χ f : Site L → ℝ) (H : J → Site L → ℝ) (x : Index L) (i : J) :=
  (1/volume L)*(χ (kt x)*f (first x)*f (kp x)*mix w H x i)

theorem entries_bound (hd : 0 < d) (hs : step L ≤ d) (hw : step L/d ≤ w)
    (ht : 32*n*step L ≤ w) (hχ : Soft d 1 n χ) (hf : Soft d 1 n f)
    (hH : Coeff d B n (fun k i => H i k)) (x : Index L) :
    At d (Ball (4^(3*n)*(multiplier n*B)/𝑉^2)) n (entries w χ f H) x := by
  have h₁ := (hχ _ (paths L).1 x).times (hf _ (first_path L) x)
  have h₂ := (h₁.times (hf _ (paths L).2.1 x)).factor (mix_bound hd hs hw ht hH x)
  apply (h₂.scale_vector (1/𝑉)).ball_up
  rw [Nat.mul_comm 3 n,pow_mul]
  exact le_of_eq (by ring)

theorem regular (hd : 0 < d) (hs : step L ≤ d) (hw : step L/d ≤ w)
    (ht : 32*n*step L ≤ w) (hc : 0 ≤ c) (hl : 1 ≤ c*L) (hb : 0 ≤ B)
    (ha : a+4*n*step L ≤ c) (ht' : ∀ k, f k ≠ 0 → height k ≤ a)
    (hχ : Soft d 1 n χ) (hf : Soft d 1 n f) (hH : Coeff d B n (fun k i => H i k)) :
    Regular d (Tray.directCost n (multiplier n*B) c) n (toSymbol (entries w χ f H)) := by
  have := multiplier_pos n
  refine Tray.regular (U:=fun x => if kp x ∈ shell L c then 4^(3*n)*(multiplier n*B)/𝑉^2 else 0)
    (fun x => ?_) (Tray.slice (B:=4^(3*n)*(multiplier n*B)) hc hl (by positivity))
  split
  · exact entries_bound hd hs hw ht hχ hf hH x
  next hx =>
    refine At.vanish (by simp [Ball]) ?_ d
    intro y hy
    have he : f (kp y) = 0 := by
      by_contra hn
      exact hx (mem_shell.mpr (((shell_move (paths L).2.1 hy).1.trans
        (add_le_add (ht' _ hn) le_rfl)).trans ha))
    funext i
    simp [entries,he]

end Hazel
end Moat
