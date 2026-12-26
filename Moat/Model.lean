module

public import Moat.Fock
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The canonical square-lattice moat Hamiltonian
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

-- Give the standard proofs for numerals stable names across module boundaries.
namespace SpecNumerals
/-- Evidence for the numeral 2 in the model. -/
theorem two : Nat.AtLeastTwo 2 := inferInstance
/-- Evidence for the numeral 4 in the contour parametrization. -/
theorem four : Nat.AtLeastTwo 4 := inferInstance
/-- Evidence for the numerator 5 of the dilute exponent. -/
theorem five : Nat.AtLeastTwo 5 := inferInstance
end SpecNumerals

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

/-- Dimensionless coupling. The hard-core branch carries no finite potential. -/
inductive Repulsion
  | finite (u : ℝ) (positive : 0 < u)
  | hard

def Repulsion.strength : Repulsion → ℝ
  | .finite u _ => u
  | .hard => 0

def Repulsion.inverse (u : Repulsion) := u.strength⁻¹

theorem Repulsion.strength_nonneg (u : Repulsion) : 0 ≤ u.strength := by
  cases u with
  | finite _ h => exact h.le
  | hard => exact le_rfl

abbrev Momentum := ℝ × ℝ

def g (q : Momentum) : ℝ := Real.cos q.1 + Real.cos q.2 - 1

def dispersion (γ : ℝ) (q : Momentum) := γ * (g q)^2

abbrev Site (L : ℕ) := ZMod L × ZMod L

def ex (L : ℕ) : Site L := (1,0)
def ey (L : ℕ) : Site L := (0,1)

def volume (L : ℕ) : ℝ := (L : ℝ)^2
def density (L N : ℕ) := (N : ℝ) / volume L

@[simp] theorem card_site (L : ℕ) [NeZero L] : Fintype.card (Site L) = L^2 := by
  simp [Site, ZMod.card, sq]

theorem volume_pos (L : ℕ) [NeZero L] : 0 < volume L := by
  have := NeZero.pos L
  unfold volume
  positivity

variable {X : Type}

def Allowed (u : Repulsion) (m : Occ X) : Prop :=
  u = .hard → ∀ x, m x ≤ 1

def Fits (u : Repulsion) (ψ : Wave X) : Prop :=
  ∀ m ∈ ψ.support, Allowed u m

theorem fits_finite (u : ℝ) (hu : 0 < u) (ψ : Wave X) : Fits (.finite u hu) ψ :=
  fun _ _ h => nomatch h

theorem Fits.of_hard {ψ : Wave X} (h : Fits .hard ψ) (u : Repulsion) : Fits u ψ :=
  fun m hm _ => h m hm rfl

def pairs [Fintype X] (ψ : Wave X) := ∑ x, ‖ann x (ann x ψ)‖ ^ 2

theorem pairs_nonneg [Fintype X] (ψ : Wave X) : 0 ≤ pairs ψ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Fits.kill {ψ : Wave X} (h : Fits .hard ψ) (x : X) : ann x (ann x ψ) = 0 := by
  ext m
  have hz : ψ (m + atom x + atom x) = 0 := by
    by_contra hn
    have := h _ (Finsupp.mem_support_iff.mpr hn) rfl x
    simp at this
  simp [ann_apply, hz]

theorem Fits.no_pairs [Fintype X] {ψ : Wave X} (h : Fits .hard ψ) : pairs ψ = 0 := by
  simp [pairs, h.kill]

variable [Fintype X]

/-- The physical canonical subspace, including the hard-core compression if requested. -/
def sector (X : Type) [Fintype X] (u : Repulsion) (N : ℕ) : Submodule ℂ (Wave X) :=
  Finsupp.supported ℂ ℂ {m | number m = N ∧ Allowed u m}

theorem mem_sector (ψ : Wave X) (u : Repulsion) (N : ℕ) :
    ψ ∈ sector X u N ↔ Fixed N ψ ∧ Fits u ψ := by
  simp only [sector, Finsupp.mem_supported, Set.subset_def, Finset.mem_coe,
    Set.mem_ofPred_eq, Fixed, Fits]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
    fun h m hm => ⟨h.1 m hm, h.2 m hm⟩⟩

theorem count_le_number (m : Occ X) (x : X) : m x ≤ number m :=
  single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ x)

instance sector_finite (u : Repulsion) (N : ℕ) : FiniteDimensional ℂ (sector X u N) := by
  have h : {m : Occ X | number m = N ∧ Allowed u m}.Finite := by
    refine (Set.finite_range (fun a : X → Fin (N+1) => fun x => (a x).val)).subset ?_
    intro m hm
    have he : number m = N := hm.1
    exact ⟨fun x => ⟨m x, Nat.lt_succ_of_le (he ▸ count_le_number m x)⟩, rfl⟩
  rw [sector, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (h.image _)

structure State (u : Repulsion) (N : ℕ) (ψ : Wave X) : Prop where
  fixed : Fixed N ψ
  fits : Fits u ψ
  unit : ‖ψ‖ = 1

theorem State.mass {u : Repulsion} {N : ℕ} {ψ : Wave X} (h : State u N ψ) :
    ∑ x, ‖ann x ψ‖ ^ 2 = (N : ℝ) := by simpa [h.unit] using h.fixed.mass

theorem State.basis (u : Repulsion) (m : Occ X) (ha : Allowed u m) :
    State u (number m) (basisKet m) := by
  refine ⟨fixed_basis m, ?_, basisKet_norm m⟩
  simpa [Fits, basisKet] using ha

def occupied (s : Finset X) : Occ X := fun x => if x ∈ s then 1 else 0

theorem occupied_state (u : Repulsion) (s : Finset X) :
    State u s.card (basisKet (occupied s)) := by
  have h : number (occupied s) = s.card := by simp [number, occupied]
  rw [← h]
  exact State.basis _ _ (fun _ x => by unfold occupied; split <;> decide)

theorem exists_hard_state (X : Type) [Fintype X] (N : ℕ) (hn : N ≤ Fintype.card X) :
    ∃ ψ : Wave X, State .hard N ψ := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := univ (α := X)) (by simpa using hn)
  exact ⟨_, hs ▸ occupied_state .hard s⟩

theorem all_on_one (u : ℝ) (hu : 0 < u) (N : ℕ) (x : X) :
    State (.finite u hu) N (basisKet (fun y => if y = x then N else 0)) := by
  have h := State.basis (.finite u hu) (fun y => if y = x then N else 0)
    (fun h => nomatch h)
  simpa [number] using h

section Box
variable {L : ℕ}

/-- The real-space square root of the kinetic energy with its sign. -/
def stencil {E : Type} [AddCommGroup E] [Module ℂ E] (v : Site L → E) (x : Site L) : E :=
  (1/2 : ℂ) • (v (x + ex L) + v (x - ex L) + v (x + ey L) + v (x - ey L)) - v x

def ga (x : Site L) : Module.End ℂ (Wave (Site L)) :=
  stencil ann x

theorem ga_apply (x : Site L) (ψ : Wave (Site L)) :
    ga x ψ = stencil (fun y => ann y ψ) x := rfl

variable [NeZero L]

def kinetic (ψ : Wave (Site L)) := ∑ x, ‖ga x ψ‖ ^ 2

/-- `u = U₀/γ`. Energy in units of γ. Compression is imposed by `State`. -/
def form (u : Repulsion) (ψ : Wave (Site L)) : ℝ :=
  kinetic ψ + (u.strength / 2) * pairs ψ

theorem kinetic_nonneg (ψ : Wave (Site L)) : 0 ≤ kinetic ψ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem form_nonneg (u : Repulsion) (ψ : Wave (Site L)) : 0 ≤ form u ψ :=
  add_nonneg (kinetic_nonneg ψ)
    (mul_nonneg (div_nonneg u.strength_nonneg (by norm_num)) (pairs_nonneg ψ))

theorem Fits.form {ψ : Wave (Site L)} (h : Fits .hard ψ) (u : Repulsion) :
    Moat.form u ψ = kinetic ψ := by simp [Moat.form, h.no_pairs]

def levels (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) : Set ℝ :=
  {a | ∃ ψ : Wave (Site L), State u N ψ ∧ a = form u ψ}

/-- Total ground energy on the canonical sector in units of γ.
Use only when the sector is inhabited. -/
def ground (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) : ℝ := sInf (levels u L N)

theorem trial {u : Repulsion} {N : ℕ} {ψ : Wave (Site L)} (h : State u N ψ) :
    ground u L N ≤ form u ψ := by
  refine csInf_le ?_ ⟨ψ, h, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨φ,_,rfl⟩
  exact form_nonneg _ _

theorem ground_nonneg (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) :
    0 ≤ ground u L N := by
  by_cases h : (levels u L N).Nonempty
  · refine le_csInf h ?_
    rintro _ ⟨ψ,_,rfl⟩
    exact form_nonneg _ _
  · simp [ground, Set.not_nonempty_iff_eq_empty.mp h]

theorem levels_nonempty (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ)
    (hn : u = .hard → N ≤ L^2) : (levels u L N).Nonempty := by
  cases u with
  | finite a ha => exact ⟨_, _, all_on_one a ha N (0 : Site L), rfl⟩
  | hard =>
    obtain ⟨ψ, hψ⟩ := exists_hard_state (Site L) N (by simpa only [card_site] using hn rfl)
    exact ⟨_, ψ, hψ, rfl⟩

theorem levels_compact (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) :
    IsCompact (levels u L N) := by
  let S := sector (Site L) u N
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  let f : S → ℝ := fun v => form u v.val
  have hc (A : Module.End ℂ (Wave (Site L))) : Continuous (fun v : S => ‖A v.val‖ ^ 2) :=
    ((A.comp S.subtype).continuous_of_finiteDimensional.norm.pow 2)
  have hf : Continuous f := by
    unfold f form kinetic pairs
    refine Continuous.add (continuous_finsetSum _ (fun i _ => hc (ga i))) ?_
    exact continuous_const.mul
      (continuous_finsetSum _ fun i _ => hc ((ann i).comp (ann i)))
  have he : levels u L N = f '' Metric.sphere 0 1 := by
    ext a
    constructor
    · rintro ⟨ψ,hψ,rfl⟩
      exact ⟨⟨ψ,(mem_sector ..).mpr ⟨hψ.fixed,hψ.fits⟩⟩,
        by simpa [Metric.mem_sphere] using hψ.unit, rfl⟩
    · rintro ⟨ψ,hψ,rfl⟩
      obtain ⟨h₁,h₂⟩ := (mem_sector ..).mp ψ.property
      exact ⟨_, ⟨h₁,h₂, by simpa [Metric.mem_sphere] using hψ⟩, rfl⟩
  rw [he]
  exact (isCompact_sphere _ _).image hf

theorem exists_ground (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ)
    (hn : u = .hard → N ≤ L^2) :
    ∃ ψ : Wave (Site L), State u N ψ ∧ ground u L N = form u ψ :=
  (levels_compact u L N).sInf_mem (levels_nonempty u L N hn)

theorem ground_le_hard (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) (hn : N ≤ L^2) :
    ground u L N ≤ ground .hard L N := by
  obtain ⟨ψ,hψ,h⟩ := exists_ground .hard L N (fun _ => hn)
  rw [h, hψ.fits.form, ← hψ.fits.form u]
  exact trial ⟨hψ.fixed,hψ.fits.of_hard u,hψ.unit⟩

theorem ground_mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (L : ℕ) [NeZero L] (N : ℕ) :
    ground (.finite a ha) L N ≤ ground (.finite b hb) L N := by
  obtain ⟨ψ,hψ,h⟩ := exists_ground (.finite b hb) L N (fun h => nomatch h)
  rw [h]
  refine (trial ⟨hψ.fixed,fits_finite _ ha ψ,hψ.unit⟩).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hab (by norm_num)) (pairs_nonneg ψ))

/-- Dimensionless per-site energy. The dummy zero-side value is never sampled
on the tail of a thermodynamic sequence. -/
def box (u : Repulsion) (L N : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    letI : NeZero L := ⟨h⟩
    ground u L N / volume L

theorem box_val (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) :
    box u L N = ground u L N / volume L := by simp [box,NeZero.ne L]

theorem box_nonneg (u : Repulsion) (L N : ℕ) : 0 ≤ box u L N := by
  by_cases h : L = 0
  · simp [box,h]
  · have : NeZero L := ⟨h⟩
    rw [box_val]
    exact div_nonneg (ground_nonneg ..) (volume_pos L).le

end Box
end Moat
