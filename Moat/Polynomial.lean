module

public import Moat.Hard

/-! # Polynomials in hard-core creators and formal differentiation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

/-- Hard-core states with at least d particles. -/
def tail (X : Type) [Fintype X] (d : ℕ) : Submodule ℂ (Wave X) :=
  Finsupp.supported ℂ ℂ {m | Allowed .hard m ∧ d ≤ number m}

theorem mem_tail {d : ℕ} {ψ : Wave X} :
    ψ ∈ tail X d ↔ Fits .hard ψ ∧ ∀ m ∈ ψ.support, d ≤ number m := by
  simp only [tail,Finsupp.mem_supported,Set.subset_def,Finset.mem_coe,Set.mem_ofPred_eq,Fits]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1,fun m hm => (h m hm).2⟩,
    fun h _ hm => ⟨h.1 _ hm,h.2 _ hm⟩⟩

theorem tail_mono {a b : ℕ} (h : a ≤ b) : tail X b ≤ tail X a := by
  intro ψ hψ
  rw [mem_tail] at *
  exact ⟨hψ.1,fun m hm => h.trans (hψ.2 m hm)⟩

theorem tail_full {ψ : Wave X} (h : ψ ∈ tail X (Fintype.card X + 1)) : ψ = 0 := by
  obtain ⟨hf,hl⟩ := mem_tail.mp h
  ext m
  rw [Finsupp.zero_apply]
  by_contra hn
  have hm := Finsupp.mem_support_iff.mpr hn
  have hu : number m ≤ Fintype.card X := by
    simpa [number] using sum_le_sum (s := univ) fun x _ => hf m hm rfl x
  exact (Nat.not_succ_le_self _) ((hl m hm).trans hu)

theorem tail_create {d : ℕ} {ψ : Wave X} (h : ψ ∈ tail X d) (x : X) :
    create x ψ ∈ tail X (d+1) := by
  obtain ⟨hf,hl⟩ := mem_tail.mp h
  rw [ket_expansion ψ,map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [map_smul,create_basis]
  refine Submodule.smul_mem _ _ ?_
  split
  · rename_i hx
    have ha := (allow_insert x m).mpr ⟨hf m hm,hx⟩
    exact mem_tail.mpr (by simpa [basisKet,Fits] using And.intro ha (hl m hm))
  · exact Submodule.zero_mem _

/-- A polynomial whose monomials all have degree at least d. -/
inductive Poly : ℕ → Op X → Prop where
  | zero (d : ℕ) : Poly d 0
  | one : Poly 0 1
  | create (i : X) : Poly 1 (HC.create i)
  | smul {A : Op X} {d : ℕ} (z : ℂ) (h : Poly d A) : Poly d (z • A)
  | add {A B : Op X} {d : ℕ} (h : Poly d A) (g : Poly d B) : Poly d (A+B)
  | mul {A B : Op X} {a b : ℕ} (h : Poly a A) (g : Poly b B) : Poly (a+b) (A*B)
  | weaken {A : Op X} {a b : ℕ} (h : Poly b A) (hle : a ≤ b) : Poly a A

namespace Poly
variable {A B : Op X} {a b : ℕ}

theorem apply_mem (ha : Poly a A) {d : ℕ} {ψ : Wave X} (h : ψ ∈ tail X d) :
    A ψ ∈ tail X (d+a) := by
  induction ha generalizing d ψ with
  | zero => exact Submodule.zero_mem _
  | one => exact h
  | create i => exact tail_create h i
  | smul z _ ih => exact Submodule.smul_mem _ z (ih h)
  | add _ _ ih ig => exact Submodule.add_mem _ (ih h) (ig h)
  | @mul A B a b _ _ ih ig =>
    rw [add_comm a b,←add_assoc]
    exact ih (ig h)
  | weaken _ hle ih => exact tail_mono (Nat.add_le_add_left hle _) (ih h)

theorem fits (ha : Poly a A) {ψ : Wave X} (h : Fits .hard ψ) : Fits .hard (A ψ) :=
  (mem_tail.mp (ha.apply_mem (mem_tail.mpr ⟨h,fun _ _ => Nat.zero_le _⟩))).1

omit [Fintype X] in
theorem commute_of (hb : Poly b B) {T : Op X}
    (h : ∀ x ψ, T (HC.create x ψ) = HC.create x (T ψ)) (ψ : Wave X) :
    T (B ψ) = B (T ψ) := by
  induction hb generalizing ψ with
  | zero => simp
  | one => rfl
  | create i => exact h i ψ
  | smul z _ ih => simp [ih]
  | add _ _ ih ig => simp [ih,ig]
  | mul _ _ ih ig => simp [ih,ig]
  | weaken _ _ ih => exact ih ψ

omit [Fintype X] in
theorem commute (ha : Poly a A) (hb : Poly b B) (ψ : Wave X) : A (B ψ) = B (A ψ) :=
  hb.commute_of (fun x χ => (ha.commute_of (create_comm x) χ).symm) ψ

omit [Fintype X] in
theorem push (ha : Poly a A) (x : X) (ψ : Wave X) : empty x (A (empty x ψ)) = empty x (A ψ) := by
  induction ha generalizing ψ with
  | zero => simp
  | one => exact empty_twice _ _
  | create i =>
    by_cases h : x = i
    · subst i; rw [empty_create,empty_create]
    · rw [empty_create_ne h,empty_create_ne h,empty_twice]
  | smul z _ ih => simp [ih]
  | add _ _ ih ig => simp [ih,ig]
  | @mul A B a b _ _ ih ig =>
    simp only [mul_apply_eq_comp]
    rw [←ih (B (empty x ψ)),ig,ih]
  | weaken _ _ ih => exact ih ψ

omit [Fintype X] in
theorem sum {I : Type} {s : Finset I} {f : I → Op X} (h : ∀ i ∈ s, Poly a (f i)) :
    Poly a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

omit [Fintype X] in
theorem pow (ha : Poly 1 A) (n : ℕ) : Poly n (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact .mul ih ha

end Poly
/-- The derivative need only agree after deletion of all terms containing the
site x. This is why diagonal kernels can be included without special cases. -/
def Diff (x : X) (A B : Op X) : Prop :=
  ∀ ψ, erase x (A ψ) = empty x (B ψ) + empty x (A (erase x ψ))

namespace Diff
variable {A B A' B' : Op X} {x : X}
omit [Fintype X]

theorem create (x y : X) : Diff x (HC.create y) (if x = y then 1 else 0) := by
  intro ψ
  rw [erase_create]
  by_cases h : x = y <;> simp [h]

theorem one (x : X) : Diff x 1 0 := by
  intro ψ; simp [empty_erase]

theorem smul (ha : Diff x A A') (z : ℂ) : Diff x (z • A) (z • A') := by
  intro ψ
  simp [ha ψ,smul_add]

theorem add (ha : Diff x A A') (hb : Diff x B B') : Diff x (A+B) (A'+B') := by
  intro ψ
  simp only [LinearMap.add_apply,map_add,ha ψ,hb ψ]
  abel

theorem mul (ha : Diff x A A') (hb : Diff x B B') {a : ℕ} (pa : Poly a A) :
    Diff x (A*B) (A'*B + A*B') := by
  intro ψ
  simp only [mul_apply_eq_comp,ha _,hb _,LinearMap.add_apply,map_add,pa.push,add_assoc]

theorem sum {I : Type} {s : Finset I} {f g : I → Op X} (h : ∀ i ∈ s, Diff x (f i) (g i)) :
    Diff x (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => intro ψ; simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact .add (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem congr (ha : Diff x A A') (he : ∀ ψ, empty x (A' ψ) = empty x (B' ψ)) :
    Diff x A B' := by
  intro ψ
  rw [ha,he]

end Diff

end HC
end Moat
