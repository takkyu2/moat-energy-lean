module

public import Moat.Cut
public import Moat.Fourier
public import Mathlib.Data.Set.Card

/-! # Packing canonical trials, including every possible integer rounding
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace


variable {L K : ℕ} [NeZero L]

abbrev Grid (K L : ℕ) := Fin (K/L) × Fin (K/L)

theorem tile_lt (i : Fin (K/L)) (x : ZMod L) : L * i.val + x.val < K := by
  calc
    L*i.val + x.val < L*(i.val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left x.val_lt _
    _ ≤ L*(K/L) := Nat.mul_le_mul_left _ i.isLt
    _ ≤ K := Nat.mul_div_le _ _

def tileCoord (i : Fin (K/L)) : ZMod L ↪ ZMod K where
  toFun x := ↑(L*i.val + x.val)
  inj' := by
    intro x y h
    have he := congrArg ZMod.val h
    dsimp only at he
    rw [ZMod.val_natCast_of_lt (tile_lt i x), ZMod.val_natCast_of_lt (tile_lt i y)] at he
    exact ZMod.val_injective _ (Nat.add_left_cancel he)

theorem tile_index (i : Fin (K/L)) (x : ZMod L) :
    (tileCoord i x).val / L = i.val := by
  change ZMod.val (↑(L*i.val+x.val) : ZMod K) / L = _
  rw [ZMod.val_natCast_of_lt (tile_lt i x), Nat.mul_add_div (NeZero.pos L),
    Nat.div_eq_of_lt x.val_lt,Nat.add_zero]

def tile (i : Grid K L) : Site L ↪ Site K :=
  (tileCoord i.1).prodMap (tileCoord i.2)

def block (i : Grid K L) : Set (Site K) := Set.range (tile i)

theorem tile_unique (i j : Grid K L) (x y : Site L) (h : tile i x = tile j y) :
    i = j := by
  have h₁ := congrArg (fun z : Site K => z.1.val / L) h
  have h₂ := congrArg (fun z : Site K => z.2.val / L) h
  exact Prod.ext (Fin.ext ((tile_index i.1 x.1).symm.trans (h₁.trans (tile_index j.1 y.1))))
    (Fin.ext ((tile_index i.2 x.2).symm.trans (h₂.trans (tile_index j.2 y.2))))

theorem tile_disjoint (s : Finset (Grid K L)) : (s : Set (Grid K L)).PairwiseDisjoint block := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y,hy⟩
  exact hij (tile_unique _ _ _ _ hy.symm)

theorem tile_area [NeZero K] (s : Finset (Grid K L)) :
    (⋃ i ∈ s, block i).ncard = s.card * L^2 := by
  let f : (↥s × Site L) → Site K := fun p => tile p.1.val p.2
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : i = j := Subtype.ext (tile_unique i.val j.val x y h)
    subst j
    exact Prod.ext rfl ((tile i.val).injective h)
  have he : (⋃ i ∈ s, block i) = Set.range f := by
    ext z
    simp only [Set.mem_iUnion, block, Set.mem_range, f]
    constructor
    · rintro ⟨i,hi,x,hx⟩
      exact ⟨(⟨i,hi⟩,x),hx⟩
    · rintro ⟨⟨⟨i,hi⟩,x⟩,hx⟩
      exact ⟨i,hi,x,hx⟩
  rw [he, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_coe, card_site]

def inside (L : ℕ) [NeZero L] : Fin (L-2) ↪ ZMod L where
  toFun j := ↑(j.val+1)
  inj' := by
    intro i j h
    have he := congrArg ZMod.val h
    dsimp only at he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he
    exact Fin.ext (by omega)

theorem inside_right (i : Fin (K/L)) (j : Fin (L-2)) :
    tileCoord i (inside L j + 1) = tileCoord i (inside L j) + 1 := by
  change (↑(L*i.val + (↑(j.val+1) + 1 : ZMod L).val) : ZMod K) =
    (↑(L*i.val + (↑(j.val+1) : ZMod L).val) : ZMod K) + 1
  rw [← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by omega)]
  simp [Nat.add_assoc]
  ring

theorem inside_left (i : Fin (K/L)) (j : Fin (L-2)) :
    tileCoord i (inside L j - 1) = tileCoord i (inside L j) - 1 := by
  have h : inside L j - 1 = (j.val : ZMod L) := by
    change (↑(j.val+1) : ZMod L) - 1 = _
    rw [Nat.cast_succ, add_sub_cancel_right]
  rw [h]
  change (↑(L*i.val + (↑j.val : ZMod L).val) : ZMod K) =
    (↑(L*i.val + (↑(j.val+1) : ZMod L).val) : ZMod K) - 1
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
    ← Nat.add_assoc, Nat.cast_succ, add_sub_cancel_right]

theorem inside_tile (i : Grid K L) (j : Fin (L-2) × Fin (L-2)) :
    Interior (tile i) ((inside L).prodMap (inside L) j) := by
  constructor <;> apply Prod.ext <;>
    simp [tile, ex, ey, inside_right, inside_left]

theorem trial_on_block [NeZero K] {N : ℕ} {u : Repulsion} {ψ : Wave (Site L)}
    (h : State u N ψ) (i : Grid K L) :
    Trial u (block i) N (form u ψ + 100 * (N : ℝ) / L) := by
  let b := (inside L).prodMap (inside L)
  apply cut_trial h (tile i) (univ.image b)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact inside_tile i j
  · rw [card_image_of_injective _ b.injective, card_univ, Fintype.card_prod,
      Fintype.card_fin]
    by_cases h : 2 ≤ L
    · have he : L = (L-2)+2 := by omega
      nlinarith
    · have h1 : L = 1 := by have := NeZero.pos L; omega
      rw [h1]
      decide

variable [NeZero K] {N M : ℕ} {u : Repulsion}

/-- Any subset can take a prescribed integer number of extra particles. -/
theorem Trial.fill (u : Repulsion) (S : Set (Site K)) (h : M ≤ S.ncard) :
    Trial u S M (9 * (M : ℝ)) := by
  rw [Set.ncard_eq_toFinset_card S] at h
  obtain ⟨s,hs,hM⟩ := exists_subset_card_eq h
  rw [← hM]
  have hψ := occupied_state .hard s
  refine ⟨_,occupied_state u s,?_,?_⟩
  · intro m hm
    have he : m = occupied s := by simpa [basisKet] using hm
    subst m
    intro x hx
    have hxs : x ∉ s := fun h' => hx (by simpa using hs h')
    simp [occupied,hxs]
  · rw [hψ.fits.form]
    exact hψ.kinetic_le

theorem Trial.topUp {S : Set (Site K)} {E : ℝ} (h : Trial u S N E)
    (hn : N ≤ M) (hroom : M + S.ncard ≤ K^2 + N) :
    ground u K M ≤ E + 9 * (M - (N : ℝ)) := by
  have ht := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card,card_site] at ht
  have hfill := Trial.fill u Sᶜ (M := M-N) (by omega)
  have he := (h.combine hfill disjoint_compl_right).bound
  rw [Nat.add_sub_of_le hn, Nat.cast_sub hn] at he
  exact he

/-- Pack p independent copies of any trial on an L-torus, then use the
uncovered sites to reach the desired number M exactly. -/
theorem packing {ψ : Wave (Site L)} (h : State u N ψ)
    (p : ℕ) (hc : p ≤ (K / L)^2) (hn : p * N ≤ M)
    (hroom : M + p * L^2 ≤ K^2 + p * N) :
    ground u K M ≤ (p : ℝ) * (form u ψ + 100 * (N : ℝ) / L) +
       9 * (M - (p : ℝ) * N) := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (n := p)
    (s := univ (α := Grid K L)) (by simpa [Grid,sq] using hc)
  have hh := Trial.assemble s block (fun _ => N)
    (fun _ => form u ψ + 100 * (N : ℝ) / L) (tile_disjoint s)
    (fun i _ => trial_on_block h i)
  rw [sum_const, sum_const, smul_eq_mul, nsmul_eq_mul, hs] at hh
  simpa only [Nat.cast_mul] using hh.topUp hn (by rwa [tile_area,hs])

theorem pack_ground (u : Repulsion) (L K N M p : ℕ) [NeZero L] [NeZero K]
    (hsmall : N ≤ L^2) (hc : p ≤ (K / L)^2) (hn : p*N ≤ M)
    (hroom : M + p*L^2 ≤ K^2 + p*N) :
    ground u K M ≤ (p : ℝ) * (ground u L N + 100 * (N : ℝ) / L) +
       9 * (M - (p : ℝ) * N) := by
  obtain ⟨_,h,hg⟩ := exists_ground u L N (fun _ => hsmall)
  rw [hg]
  exact packing h p hc hn hroom

end Moat
