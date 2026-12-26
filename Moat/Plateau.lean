module

public import Moat.CutbackUniform
public import Moat.PaneFrame
public import Moat.ScreenSplit

/-! # Two concentric lattice disks with a small relative area increment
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

theorem slow {v : ℕ → ℝ} (hn : 150000 ≤ n*ε) (he : 0 < ε)
    (hp : 0 < v 0) (hv : Monotone v) (ht : v n ≤ 150000 * v 0) :
    ∃ i < n, v (i+1) ≤ (1+ε)*v i := by
  by_contra! h
  have hh (i : ℕ) (hi : i ≤ n) : (1+i*ε)*v 0 ≤ v i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hw := h i hi
      have hl := hv (Nat.zero_le i)
      push_cast
      linarith only [ih (Nat.le_of_succ_le hi),hw,mul_le_mul_of_nonneg_left hl he.le]
  linarith only [hh n le_rfl,ht,hp,mul_le_mul_of_nonneg_right hn hp.le]

theorem disk_mono (L : ℕ) [NeZero L] (h : s ≤ t) : disk L s ⊆ disk L t :=
  fun _ hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩

theorem lower_disk (L : ℕ) [NeZero L] (hr : 0 < r) (hr' : r ≤ 1/20) :
    (r^2*volume L)/1024 ≤ ((disk L r).card:ℝ) :=
  (part_bound hr hr').1.trans (Nat.cast_le.mpr (card_le_card (part_bound hr hr').2))

def shellRadius (s : ℝ) (n : ℕ) := 16*n*s

theorem radius_pos (hn : 1 ≤ n) (hs : 0 < s) : 0 < shellRadius s n := by
  have hp : 0 < n := hn
  unfold shellRadius
  positivity

theorem radius_le (hn : 1 ≤ n) (hs : 0 < s) : s ≤ shellRadius s n := by
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact le_mul_of_one_le_left hs.le (by linarith only [hi])

theorem disks (L : ℕ) [NeZero L] (hn : 1 ≤ n) (hn' : 150000 ≤ n*ε) (he : 0 < ε)
    (hs : 0 < s) (hr : shellRadius s n ≤ 1/20) (hl : 1 ≤ s*L) :
    ∃ r, shellRadius s n ≤ r ∧ r+16*s ≤ 2*shellRadius s n ∧
      ((disk L (r+16*s)).card:ℝ) ≤ (1+ε)*(disk L r).card := by
  let u (i : ℕ) := shellRadius s n + 16*i*s
  have um : Monotone u := by
    intro i j hij
    unfold u
    gcongr
  have u₀ : u 0 = shellRadius s n := by simp [u]
  have u₁ : u n = 2*shellRadius s n := by unfold u shellRadius; ring
  let v (i : ℕ) := ((disk L (u i)).card:ℝ)
  have hv : Monotone v := fun _ _ h => Nat.cast_le.mpr (card_le_card (disk_mono L (um h)))
  have h₀ := radius_pos hn hs
  have hL := hl.trans (mul_le_mul_of_nonneg_right (radius_le hn hs) (Nat.cast_nonneg _))
  have h₁ : (shellRadius s n)^2*volume L/1024 ≤ v 0 := by
    unfold v
    rw [u₀]
    exact lower_disk _ h₀ hr
  have h₂ : v n ≤ 150000*v 0 := by
    have hu : v n ≤ 36*(2*shellRadius s n)^2*volume L := by
      unfold v
      rw [u₁]
      exact disk_card (by positivity) (by linarith) (by linarith)
    linarith only [h₁,hu,show 0 ≤ v 0 from Nat.cast_nonneg _]
  have := volume_pos L
  obtain ⟨i,hi,h⟩ := slow hn' he (lt_of_lt_of_le (by positivity) h₁) hv h₂
  have hx : u (i+1) = u i+16*s := by unfold u; push_cast; ring
  refine ⟨u i,u₀.symm.trans_le (um (Nat.zero_le _)),hx ▸ (um hi).trans_eq u₁,?_⟩
  rw [←hx]
  exact h

end Plateau
end Moat
