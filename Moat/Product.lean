module

public import Moat.Model

/-! # Tensor products on disjoint sets of sites
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

variable {X : Type} {S T : Set X} {ψ φ ξ η : Wave X}

def InRegion (S : Set X) (m : Occ X) : Prop := ∀ x, x ∉ S → m x = 0

def Localized (S : Set X) (ψ : Wave X) : Prop := ∀ m ∈ ψ.support, InRegion S m

theorem Localized.mono (h : Localized S ψ) (hst : S ⊆ T) : Localized T ψ :=
  fun m hm x hx => h m hm x (fun hs => hx (hst hs))

theorem Localized.ann (h : Localized S ψ) (x : X) : Localized S (Moat.ann x ψ) := by
  intro m hm y hy
  rw [Finsupp.mem_support_iff, ann_apply] at hm
  have he := h (m + atom x) (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm)) y hy
  exact (Nat.add_eq_zero_iff.mp he).1

theorem Localized.vacant (h : Localized S ψ) {x : X} (hx : x ∉ S) : Moat.ann x ψ = 0 := by
  ext m
  have hz : ψ (m + atom x) = 0 := by
    by_contra hn
    have := h _ (Finsupp.mem_support_iff.mpr hn) x hx
    simp at this
  simp [ann_apply,hz]

theorem localized_iff (S : Set X) (ψ : Wave X) :
    Localized S ψ ↔ ψ ∈ Finsupp.supported ℂ ℂ {m | InRegion S m} := by
  rw [Finsupp.mem_supported]
  rfl

theorem inner_disjoint {ι : Type} {f g : ι →₀ ℂ}
    (h : ∀ i ∈ g.support, f i = 0) : ⟪f,g⟫_ℂ = 0 := by
  rw [inner_ket, pairing]
  exact sum_eq_zero fun i hi => by rw [h i hi, map_zero, zero_mul]

/-- On disjoint supports this is the canonical occupation-basis tensor product. -/
def joinWave (X : Type) : Wave X →ₗ[ℂ] Wave X →ₗ[ℂ] Wave X :=
  Finsupp.linearCombination ℂ fun m =>
    Finsupp.linearCombination ℂ fun n => basisKet (m+n)

local infixr:72 " ⊠ " => joinWave _

@[simp] theorem join_basis (m n : Occ X) :
    basisKet m ⊠ basisKet n = basisKet (m+n) := by
  simp [joinWave,basisKet,Finsupp.linearCombination_single]

theorem join_expand (ψ φ : Wave X) :
    ψ ⊠ φ = ∑ m ∈ ψ.support, ∑ n ∈ φ.support, (ψ m * φ n) • basisKet (m+n) := by
  conv => lhs; rw [ket_expansion ψ,ket_expansion φ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum,
    join_basis, smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

theorem join_support {m : Occ X} (hm : m ∈ (ψ ⊠ φ).support) :
    ∃ i ∈ ψ.support, ∃ j ∈ φ.support, m = i+j := by
  by_contra! h
  rw [Finsupp.mem_support_iff] at hm
  apply hm
  rw [join_expand, ← inner_basis_left]
  simp only [inner_sum, inner_smul_right, inner_basis_left]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  simp [basisKet, (h i hi j hj).symm]

theorem Localized.join (hp : Localized S ψ) (hq : Localized T φ) :
    Localized (S ∪ T) (ψ ⊠ φ) := by
  intro m hm x hx
  obtain ⟨i,hi,j,hj,rfl⟩ := join_support hm
  rw [Pi.add_apply, hp i hi x (fun hs => hx (.inl hs)),
    hq j hj x (fun ht => hx (.inr ht)), add_zero]

theorem InRegion.unique {i j m n : Occ X} (h : Disjoint S T)
    (hi : InRegion S i) (hj : InRegion T j) (hm : InRegion S m) (hn : InRegion T n) :
    m + n = i + j ↔ m = i ∧ n = j := by
  refine ⟨fun he => ?_, fun ⟨h₁,h₂⟩ => by rw [h₁,h₂]⟩
  have h₁ : m = i := by
    ext x
    by_cases hx : x ∈ S
    · have ht := Set.disjoint_left.mp h hx
      simpa [hj x ht, hn x ht] using congrFun he x
    · rw [hm x hx, hi x hx]
  exact ⟨h₁, add_left_cancel (h₁ ▸ he : i + n = i + j)⟩

theorem Localized.join_value (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ)
    {m n : Occ X} (hm : InRegion S m) (hn : InRegion T n) :
    (ψ ⊠ φ) (m+n) = ψ m * φ n := by
  rw [join_expand, ← inner_basis_left]
  simp only [inner_sum, inner_smul_right, inner_basis_left]
  calc
    _ = ∑ i ∈ ψ.support, ∑ j ∈ φ.support,
        if i = m then (if j = n then ψ i * φ j else 0) else 0 := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      change ψ i * φ j * Finsupp.single (i+j) (1 : ℂ) (m+n) = _
      rw [Finsupp.single_apply]
      simp only [InRegion.unique h hm hn (hp i hi) (hq j hj)]
      split_ifs <;> simp_all
    _ = _ := by simp [Finsupp.mem_support_iff]; split_ifs <;> simp_all

theorem join_inner (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ)
    (hr : Localized S ξ) (ht : Localized T η) :
    ⟪ψ ⊠ φ, ξ ⊠ η⟫_ℂ = ⟪ψ,ξ⟫_ℂ * ⟪φ,η⟫_ℂ := by
  rw [join_expand ξ η, inner_ket ψ, inner_ket φ, pairing, pairing, sum_mul_sum]
  simp only [inner_sum, inner_smul_right, inner_basis_right]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [Localized.join_value h hp hq (hr i hi) (ht j hj), map_mul]
  ring

theorem join_norm (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) :
    ‖ψ ⊠ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have e := join_inner h hp hq hp hq
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at e
  have he : ‖ψ ⊠ φ‖^2 = (‖ψ‖ * ‖φ‖)^2 := by
    apply Complex.ofReal_injective
    rw [mul_pow]
    push_cast
    exact e
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he

theorem join_comm (ψ φ : Wave X) : ψ ⊠ φ = φ ⊠ ψ := by
  rw [join_expand,join_expand,sum_comm]
  simp only [add_comm,mul_comm]

theorem join_ann_basis_left (m n : Occ X) (x : X) (hn : n x = 0) :
    ann x (basisKet (m+n)) = (ann x (basisKet m)) ⊠ basisKet n := by
  rcases split_occ x m with hm|⟨k,rfl⟩
  · rw [ann_zero x m hm, ann_zero x _ (by simp [hm,hn]), map_zero]
    rfl
  · rw [add_right_comm k (atom x) n, ann_add_atom, ann_add_atom, map_smul,
      LinearMap.smul_apply, join_basis]
    simp [hn]

theorem join_ann_left (ψ : Wave X) (hq : Localized T φ) {x : X} (hx : x ∉ T) :
    ann x (ψ ⊠ φ) = (ann x ψ) ⊠ φ := by
  rw [ket_expansion ψ, ket_expansion φ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, join_basis]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [join_ann_basis_left _ _ _ (hq j hj x hx)]

theorem join_ann (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) (x : X) :
    ann x (ψ ⊠ φ) = (ann x ψ) ⊠ φ + ψ ⊠ (ann x φ) := by
  by_cases hx : x ∈ T
  · have hs := Set.disjoint_right.mp h hx
    rw [join_comm, join_ann_left _ hp hs, hp.vacant hs, map_zero, LinearMap.zero_apply,
      zero_add, join_comm]
  · rw [join_ann_left _ hq hx, hq.vacant hx, map_zero, add_zero]

variable [Fintype X] {u : Repulsion} {N M : ℕ}

theorem State.join (hψ : State u N ψ) (hφ : State u M φ)
    (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) :
    State u (N + M) (ψ ⊠ φ) := by
  refine ⟨?_, ?_, by rw [join_norm h hp hq, hψ.unit,hφ.unit,one_mul]⟩
  · intro m hm
    obtain ⟨i,hi,j,hj,rfl⟩ := join_support hm
    rw [number_add,hψ.fixed i hi,hφ.fixed j hj]
  · intro m hm hu x
    obtain ⟨i,hi,j,hj,rfl⟩ := join_support hm
    rw [Pi.add_apply]
    by_cases hx : x ∈ S
    · rw [hq j hj x (Set.disjoint_left.mp h hx), add_zero]
      exact hψ.fits _ hi hu x
    · rw [hp i hi x hx, zero_add]
      exact hφ.fits _ hj hu x

theorem Fixed.ann_inner {ψ : Wave X} (h : Fixed N ψ) (x : X) :
    ⟪Moat.ann x ψ, ψ⟫_ℂ = 0 := by
  refine inner_disjoint fun m hm => ?_
  have hz : ψ (m + atom x) = 0 := by
    by_contra hn
    have hh := h _ (Finsupp.mem_support_iff.mpr hn)
    simp [h _ hm] at hh
  rw [ann_apply,hz,mul_zero]

theorem ann_inner_join (hψ : State u N ψ) (hφ : State u M φ)
    (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) (x y : X) :
    ⟪ann x (ψ ⊠ φ),ann y (ψ ⊠ φ)⟫_ℂ =
      ⟪ann x ψ,ann y ψ⟫_ℂ + ⟪ann x φ,ann y φ⟫_ℂ := by
  rw [join_ann h hp hq, join_ann h hp hq, inner_add_left, inner_add_right, inner_add_right,
    join_inner h (hp.ann x) hq (hp.ann y) hq, join_inner h (hp.ann x) hq hp (hq.ann y),
    join_inner h hp (hq.ann x) (hp.ann y) hq, join_inner h hp (hq.ann x) hp (hq.ann y)]
  simp [hψ.fixed.ann_inner, hφ.fixed.ann_inner, inner_self_eq_norm_sq_to_K,
    hψ.unit, hφ.unit]

theorem pairs_join (hψ : State u N ψ) (hφ : State u M φ)
    (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) :
    pairs (ψ ⊠ φ) = pairs ψ + pairs φ := by
  unfold pairs
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ T
  · have hs := Set.disjoint_right.mp h hx
    rw [join_comm, join_ann_left _ hp hs, join_ann_left _ hp hs,
      join_norm h.symm ((hq.ann x).ann x) hp, hψ.unit, hp.vacant hs]
    simp
  · rw [join_ann_left _ hq hx, join_ann_left _ hq hx,
      join_norm h ((hp.ann x).ann x) hq, hφ.unit, hq.vacant hx]
    simp

section Box
variable {L : ℕ} [NeZero L] {ψ φ : Wave (Site L)} {S T : Set (Site L)}

theorem kinetic_join (hψ : State u N ψ) (hφ : State u M φ)
    (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) :
    kinetic (ψ ⊠ φ) = kinetic ψ + kinetic φ := by
  unfold kinetic
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have ha (y : Site L) : ⟪ga x (ψ ⊠ φ), ann y (ψ ⊠ φ)⟫_ℂ =
      ⟪ga x ψ, ann y ψ⟫_ℂ + ⟪ga x φ, ann y φ⟫_ℂ := by
    simp only [ga_apply, stencil, inner_sub_left, inner_smul_left, inner_add_left,
      ann_inner_join hψ hφ h hp hq, mul_add]
    abel
  have he : ⟪ga x (ψ ⊠ φ), ga x (ψ ⊠ φ)⟫_ℂ =
      ⟪ga x ψ, ga x ψ⟫_ℂ + ⟪ga x φ, ga x φ⟫_ℂ := by
    simp only [ga_apply, stencil] at ha
    simp only [ga_apply, stencil, inner_sub_right, inner_smul_right, inner_add_right, ha,
      mul_add]
    abel
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he, map_add, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq]

theorem form_join (hψ : State u N ψ) (hφ : State u M φ)
    (h : Disjoint S T) (hp : Localized S ψ) (hq : Localized T φ) :
    form u (ψ ⊠ φ) = form u ψ + form u φ := by
  rw [form,form,form,kinetic_join hψ hφ h hp hq,pairs_join hψ hφ h hp hq,mul_add]
  abel

/-- A genuine normalized fixed-number trial vector, empty outside S. -/
def Trial (u : Repulsion) {L : ℕ} [NeZero L] (S : Set (Site L)) (N : ℕ) (E : ℝ) : Prop :=
  ∃ ψ : Wave (Site L), State u N ψ ∧ Localized S ψ ∧ form u ψ ≤ E

variable {E F : ℝ}

theorem Trial.bound (ht : Trial u S N E) : ground u L N ≤ E := by
  obtain ⟨_,hs,_,he⟩ := ht
  exact (trial hs).trans he

theorem Trial.weaken (ht : Trial u S N E) (hst : S ⊆ T) (hef : E ≤ F) :
    Trial u T N F := by
  obtain ⟨ψ,hs,hl,he⟩ := ht
  exact ⟨ψ,hs,hl.mono hst, he.trans hef⟩

theorem Trial.combine (hp : Trial u S N E) (hq : Trial u T M F) (h : Disjoint S T) :
    Trial u (S ∪ T) (N+M) (E+F) := by
  obtain ⟨ψ,hψ,hp,h₁⟩ := hp
  obtain ⟨φ,hφ,hq,h₂⟩ := hq
  refine ⟨_, hψ.join hφ h hp hq, hp.join hq, ?_⟩
  rw [form_join hψ hφ h hp hq]
  exact add_le_add h₁ h₂

theorem Trial.vacuum (u : Repulsion) (S : Set (Site L)) : Trial u S 0 0 := by
  have hz (x : Site L) := ann_zero x 0 rfl
  have hs := State.basis .hard (0 : Occ (Site L)) (fun _ _ => Nat.zero_le _)
  refine ⟨basisKet 0, ⟨by simpa using hs.fixed,hs.fits.of_hard u,hs.unit⟩, ?_, ?_⟩
  · simp [Localized, basisKet, InRegion]
  · rw [hs.fits.form]
    simp [kinetic, ga_apply, stencil, hz]

theorem Trial.assemble {I : Type} (s : Finset I) (R : I → Set (Site L))
    (n : I → ℕ) (e : I → ℝ)
    (hd : (s : Set I).PairwiseDisjoint R)
    (ht : ∀ i ∈ s, Trial u (R i) (n i) (e i)) :
    Trial u (⋃ i ∈ s, R i) (∑ i ∈ s, n i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Trial.vacuum _ _
  | @insert i s hi ih =>
    have h' := ih (hd.subset (by simp)) (fun j hj => ht j (mem_insert_of_mem hj))
    have hd' : Disjoint (R i) (⋃ j ∈ s, R j) := by
      simp only [Set.disjoint_iUnion_right]
      intro j hj
      exact hd (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have he : (⋃ j ∈ insert i s, R j) = R i ∪ ⋃ j ∈ s, R j := by ext; simp
    rw [sum_insert hi, sum_insert hi, he]
    exact (ht i (mem_insert_self ..)).combine h' hd'

end Box

end Moat
