import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith

/-!
# Permutation Code `M(n, d)` Slice-Decomposition and Symmetry Core

This file provides a self-contained, kernel-checked Lean 4 formalization (zero `sorry`,
zero `native_decide`, standard axioms only) of the exact algebraic and combinatorial core
used in slice-decomposition upper bounds for permutation codes, in particular `M(7, 5) ≤ 105`:

1. **Hamming Distance & Permutation Codes (`hammingDist`, `IsPermCode`, `maxPermCodeCard`):**
   Basic metric properties and maximum code cardinality `M(n, d)`.
2. **Full `(S_n × S_n) ⋊ C_2` Isometry Group (`PermIsometry`):**
   Exact distance and code invariance under left multiplication `g * ·`, right
   multiplication `· * h`, inversion `(·)⁻¹`, and the full semidirect product group
   `PermIsometry n` acting on `Equiv.Perm (Fin n)`.
3. **Coordinate-Value Slices & Tail Embedding Bijection (`slice`, `card_eq_sum_slice`,
   `sliceEquiv`, `tailMap`, `card_slice_le_maxPermCodeCard`, `maxPermCodeCard_succ_le`):**
   Exact fiberwise partition `|C| = ∑ v, |slice C i v|`, distance-preserving bijection from
   any slice of an `(n+1, d)`-code to an `(n, d)`-code, and the elementary bounds
   `|slice C i v| ≤ M(n, d)` and `|C| ≤ (n + 1) * M(n, d)`.
4. **Inversion-Slice Symmetry Reduction Lemma (`card_slice_image_inv`,
   `inversion_slice_symmetry_reduction`, `normalized_inversion_slice_symmetry_reduction`):**
   Exact proof that `(slice (C.image Inv.inv) i v).card = (slice C v i).card` and that
   eliminating codes with a slice of size `> k` (even after normalizing to `(0, 0)`) bounds
   every slice of both `C` and `C⁻¹` by `k`.
5. **Compatibility-Graph Slice Upper Bound Lemma (`compatGraph`, `sliceSub_isClique`,
   `compat_graph_slice_upper_bound_cliqueNum`, `compat_graph_slice_upper_bound`,
   `m75_slice_decomposition_bound`):**
   Fixing `C₀ = slice C 0 0`, every other slice `slice C 0 v` (`v ≠ 0`) forms a clique in
   the compatibility graph `U_v(C₀)`, giving
   `|C| ≤ |C₀| + ∑ v ≠ 0, min s_max (cliqueNum (U_v(C₀)))`.
-/

namespace PermCodeM75

/-! ### Section 1: Hamming Distance and Permutation Codes -/

/-- The Hamming distance between two permutations of `Fin n`: the number of coordinates
where they disagree. -/
def hammingDist {n : ℕ} (p q : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => p i ≠ q i)).card

/-- A permutation code of length `n` and minimum Hamming distance `d`. -/
def IsPermCode (n d : ℕ) (C : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → d ≤ hammingDist p q

theorem hammingDist_self {n : ℕ} (p : Equiv.Perm (Fin n)) :
    hammingDist p p = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    hammingDist p q = hammingDist q p := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDist_eq_zero_iff {n : ℕ} {p q : Equiv.Perm (Fin n)} :
    hammingDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold hammingDist at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact Equiv.ext fun i => by
      by_contra hne
      exact h (Finset.mem_univ i) hne
  · rintro rfl
    exact hammingDist_self p

theorem hammingDist_le {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    hammingDist p q ≤ n := by
  unfold hammingDist
  calc
    (Finset.univ.filter (fun i : Fin n => p i ≠ q i)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem hammingDist_triangle {n : ℕ} (p q r : Equiv.Perm (Fin n)) :
    hammingDist p r ≤ hammingDist p q + hammingDist q r := by
  unfold hammingDist
  have hsub :
      Finset.univ.filter (fun i : Fin n => p i ≠ r i) ⊆
        Finset.univ.filter (fun i : Fin n => p i ≠ q i) ∪
          Finset.univ.filter (fun i : Fin n => q i ≠ r i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hpq : p i = q i
    · right
      rwa [← hpq]
    · left
      exact hpq
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem IsPermCode.subset {n d : ℕ} {C D : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) (hsub : D ⊆ C) : IsPermCode n d D :=
  fun p hp q hq hpq => hC p (hsub hp) q (hsub hq) hpq

theorem IsPermCode.mono_dist {n d₁ d₂ : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hd : d₁ ≤ d₂) (hC : IsPermCode n d₂ C) : IsPermCode n d₁ C :=
  fun p hp q hq hpq => hd.trans (hC p hp q hq hpq)

/-- Maximum cardinality `M(n, d)` of an `(n, d)`-permutation code. -/
noncomputable def maxPermCodeCard (n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun C : Finset (Equiv.Perm (Fin n)) => IsPermCode n d C)).sup
    Finset.card

theorem card_le_maxPermCodeCard {n d : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) : C.card ≤ maxPermCodeCard n d := by
  classical
  unfold maxPermCodeCard
  exact Finset.le_sup (f := Finset.card) (by simp [hC])

theorem maxPermCodeCard_le_iff {n d B : ℕ} :
    maxPermCodeCard n d ≤ B ↔
      ∀ C : Finset (Equiv.Perm (Fin n)), IsPermCode n d C → C.card ≤ B := by
  classical
  unfold maxPermCodeCard
  rw [Finset.sup_le_iff]
  simp

/-! ### Section 2: Exact Isometry Invariance under `(S_n × S_n) ⋊ C_2` -/

theorem hammingDist_mul_left {n : ℕ} (g p q : Equiv.Perm (Fin n)) :
    hammingDist (g * p) (g * q) = hammingDist p q := by
  unfold hammingDist
  congr 1
  ext i
  simp [Equiv.Perm.mul_apply, g.injective.ne_iff]

theorem hammingDist_mul_right {n : ℕ} (p q h : Equiv.Perm (Fin n)) :
    hammingDist (p * h) (q * h) = hammingDist p q := by
  unfold hammingDist
  refine Finset.card_bij (fun i _ => h i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ hEq
    exact h.injective hEq
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨h⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [Equiv.Perm.mul_apply] using hj.2

theorem hammingDist_inv {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    hammingDist p⁻¹ q⁻¹ = hammingDist p q := by
  calc
    hammingDist p⁻¹ q⁻¹
        = hammingDist (q * p⁻¹) (q * q⁻¹) := (hammingDist_mul_left q p⁻¹ q⁻¹).symm
    _ = hammingDist (q * p⁻¹ * p) (q * q⁻¹ * p) := (hammingDist_mul_right _ _ p).symm
    _ = hammingDist q p := by simp [mul_assoc]
    _ = hammingDist p q := hammingDist_comm q p

theorem isPermCode_image_mul_left {n d : ℕ} (g : Equiv.Perm (Fin n))
    {C : Finset (Equiv.Perm (Fin n))} (hC : IsPermCode n d C) :
    IsPermCode n d (C.image (g * ·)) := by
  intro p' hp' q' hq' hne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hammingDist_mul_left]
  exact hC p hp q hq (fun h => hne (by rw [h]))

theorem card_image_mul_left {n : ℕ} (g : Equiv.Perm (Fin n))
    (C : Finset (Equiv.Perm (Fin n))) :
    (C.image (g * ·)).card = C.card :=
  Finset.card_image_of_injective C (mul_right_injective g)

theorem isPermCode_image_mul_right {n d : ℕ} (h : Equiv.Perm (Fin n))
    {C : Finset (Equiv.Perm (Fin n))} (hC : IsPermCode n d C) :
    IsPermCode n d (C.image (· * h)) := by
  intro p' hp' q' hq' hne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hammingDist_mul_right]
  exact hC p hp q hq (fun hEq => hne (by rw [hEq]))

theorem card_image_mul_right {n : ℕ} (h : Equiv.Perm (Fin n))
    (C : Finset (Equiv.Perm (Fin n))) :
    (C.image (· * h)).card = C.card :=
  Finset.card_image_of_injective C (mul_left_injective h)

theorem isPermCode_image_inv {n d : ℕ}
    {C : Finset (Equiv.Perm (Fin n))} (hC : IsPermCode n d C) :
    IsPermCode n d (C.image Inv.inv) := by
  intro p' hp' q' hq' hne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hammingDist_inv]
  exact hC p hp q hq (fun hEq => hne (by rw [hEq]))

theorem card_image_inv {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) :
    (C.image Inv.inv).card = C.card :=
  Finset.card_image_of_injective C inv_injective

/-- The full Hamming isometry group `(S_n × S_n) ⋊ C_2` acting on `Equiv.Perm (Fin n)`:
- `(g, h, false)` acts by `p ↦ g * p * h⁻¹`,
- `(g, h, true)` acts by `p ↦ g * p⁻¹ * h⁻¹`. -/
@[ext]
structure PermIsometry (n : ℕ) where
  left : Equiv.Perm (Fin n)
  right : Equiv.Perm (Fin n)
  invert : Bool
  deriving DecidableEq

namespace PermIsometry

def mul {n : ℕ} (σ τ : PermIsometry n) : PermIsometry n :=
  if σ.invert then
    ⟨σ.left * τ.right, σ.right * τ.left, !τ.invert⟩
  else
    ⟨σ.left * τ.left, σ.right * τ.right, τ.invert⟩

def one (n : ℕ) : PermIsometry n := ⟨1, 1, false⟩

def inv {n : ℕ} (σ : PermIsometry n) : PermIsometry n :=
  if σ.invert then
    ⟨σ.right⁻¹, σ.left⁻¹, true⟩
  else
    ⟨σ.left⁻¹, σ.right⁻¹, false⟩

instance {n : ℕ} : Group (PermIsometry n) where
  mul := mul
  one := one n
  inv := inv
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    cases a with | mk al ar ab =>
    cases b with | mk bl br bb =>
    cases c with | mk cl cr cb =>
    cases ab <;> cases bb <;> cases cb <;> simp [mul, mul_assoc]
  one_mul a := by
    change mul (one n) a = a
    cases a with | mk al ar ab =>
    cases ab <;> simp [mul, one]
  mul_one a := by
    change mul a (one n) = a
    cases a with | mk al ar ab =>
    cases ab <;> simp [mul, one]
  inv_mul_cancel a := by
    change mul (inv a) a = one n
    cases a with | mk al ar ab =>
    cases ab <;> simp [mul, inv, one]

def apply {n : ℕ} (σ : PermIsometry n) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if σ.invert then σ.left * p⁻¹ * σ.right⁻¹ else σ.left * p * σ.right⁻¹

instance {n : ℕ} : MulAction (PermIsometry n) (Equiv.Perm (Fin n)) where
  smul := apply
  one_smul p := by
    change apply (one n) p = p
    simp [apply, one]
  mul_smul σ τ p := by
    change apply (mul σ τ) p = apply σ (apply τ p)
    cases σ with | mk sl sr sb =>
    cases τ with | mk tl tr tb =>
    cases sb <;> cases tb <;> simp [mul, apply, mul_assoc]

theorem smul_def {n : ℕ} (σ : PermIsometry n) (p : Equiv.Perm (Fin n)) :
    σ • p = if σ.invert then σ.left * p⁻¹ * σ.right⁻¹ else σ.left * p * σ.right⁻¹ :=
  rfl

theorem hammingDist_smul {n : ℕ} (σ : PermIsometry n) (p q : Equiv.Perm (Fin n)) :
    hammingDist (σ • p) (σ • q) = hammingDist p q := by
  cases σ with | mk l r b =>
  cases b
  · simp only [smul_def, Bool.false_eq_true, ↓reduceIte]
    rw [hammingDist_mul_right, hammingDist_mul_left]
  · simp only [smul_def, ↓reduceIte]
    rw [hammingDist_mul_right, hammingDist_mul_left, hammingDist_inv]

theorem smul_injective {n : ℕ} (σ : PermIsometry n) :
    Function.Injective (fun p : Equiv.Perm (Fin n) => σ • p) := by
  intro p q h
  have h' := congrArg (σ⁻¹ • ·) h
  simpa [inv_smul_smul] using h'

theorem isPermCode_image {n d : ℕ} (σ : PermIsometry n)
    {C : Finset (Equiv.Perm (Fin n))} (hC : IsPermCode n d C) :
    IsPermCode n d (C.image (σ • ·)) := by
  intro p' hp' q' hq' hne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hammingDist_smul]
  exact hC p hp q hq (fun hEq => hne (by rw [hEq]))

theorem card_image {n : ℕ} (σ : PermIsometry n) (C : Finset (Equiv.Perm (Fin n))) :
    (C.image (σ • ·)).card = C.card :=
  Finset.card_image_of_injective C (smul_injective σ)

end PermIsometry

/-! ### Section 3: Coordinate-Value Slices and Tail Embedding Bijection -/

/-- The coordinate-value slice `{p ∈ C | p i = v}`. -/
def slice {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  C.filter (fun p => p i = v)

theorem mem_slice {n : ℕ} {C : Finset (Equiv.Perm (Fin n))} {i v : Fin n}
    {p : Equiv.Perm (Fin n)} :
    p ∈ slice C i v ↔ p ∈ C ∧ p i = v :=
  Finset.mem_filter

theorem slice_subset {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :
    slice C i v ⊆ C :=
  Finset.filter_subset _ _

/-- Exact fiberwise partition of a code `C` by the value at coordinate `i`. -/
theorem card_eq_sum_slice {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (i : Fin n) :
    C.card = ∑ v : Fin n, (slice C i v).card := by
  unfold slice
  exact Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin n) => p i)
    (s := C) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)

/-- Left/right transposition isometry sending the slice `(i, v)` to the slice `(0, 0)`. -/
def shiftToZero {n : ℕ} (i v : Fin (n + 1)) (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap v 0 * p * Equiv.swap i 0

theorem shiftToZero_involutive {n : ℕ} (i v : Fin (n + 1)) :
    Function.Involutive (shiftToZero i v) := by
  intro p
  simp [shiftToZero, mul_assoc, Equiv.swap_mul_self]

theorem shiftToZero_injective {n : ℕ} (i v : Fin (n + 1)) :
    Function.Injective (shiftToZero i v) :=
  (shiftToZero_involutive i v).injective

theorem hammingDist_shiftToZero {n : ℕ} (i v : Fin (n + 1))
    (p q : Equiv.Perm (Fin (n + 1))) :
    hammingDist (shiftToZero i v p) (shiftToZero i v q) = hammingDist p q := by
  unfold shiftToZero
  rw [hammingDist_mul_right, hammingDist_mul_left]

theorem shiftToZero_apply_zero_iff {n : ℕ} (i v : Fin (n + 1))
    (p : Equiv.Perm (Fin (n + 1))) :
    shiftToZero i v p 0 = 0 ↔ p i = v := by
  simp only [shiftToZero, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  constructor
  · intro h
    have h' := congrArg (Equiv.swap v 0) h
    simpa [Equiv.swap_apply_right] using h'
  · intro h
    rw [h, Equiv.swap_apply_left]

theorem isPermCode_image_shiftToZero {n d : ℕ} (i v : Fin (n + 1))
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C) :
    IsPermCode (n + 1) d (C.image (shiftToZero i v)) := by
  intro p' hp' q' hq' hne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hammingDist_shiftToZero]
  exact hC p hp q hq (fun hEq => hne (by rw [hEq]))

theorem card_image_shiftToZero {n : ℕ} (i v : Fin (n + 1))
    (C : Finset (Equiv.Perm (Fin (n + 1)))) :
    (C.image (shiftToZero i v)).card = C.card :=
  Finset.card_image_of_injective C (shiftToZero_injective i v)

theorem slice_image_shiftToZero {n : ℕ} (i v : Fin (n + 1))
    (C : Finset (Equiv.Perm (Fin (n + 1)))) :
    slice (C.image (shiftToZero i v)) 0 0 = (slice C i v).image (shiftToZero i v) := by
  ext q
  simp only [mem_slice, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h0⟩
    exact ⟨p, ⟨hp, (shiftToZero_apply_zero_iff i v p).mp h0⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hiv⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, (shiftToZero_apply_zero_iff i v p).mpr hiv⟩

theorem card_slice_image_shiftToZero {n : ℕ} (i v : Fin (n + 1))
    (C : Finset (Equiv.Perm (Fin (n + 1)))) :
    (slice (C.image (shiftToZero i v)) 0 0).card = (slice C i v).card := by
  rw [slice_image_shiftToZero, Finset.card_image_of_injective _ (shiftToZero_injective i v)]

/-- Embed a permutation of `Fin n` into `Equiv.Perm (Fin (n + 1))` by fixing `0`. -/
def embZero {n : ℕ} (q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun x => (q x).succ)
  invFun := Fin.cases 0 (fun x => (q⁻¹ x).succ)
  left_inv := by
    intro y
    refine Fin.cases ?_ ?_ y
    · simp
    · intro x
      simp
  right_inv := by
    intro y
    refine Fin.cases ?_ ?_ y
    · simp
    · intro x
      simp

@[simp]
theorem embZero_zero {n : ℕ} (q : Equiv.Perm (Fin n)) :
    embZero q 0 = 0 :=
  rfl

@[simp]
theorem embZero_succ {n : ℕ} (q : Equiv.Perm (Fin n)) (x : Fin n) :
    embZero q x.succ = (q x).succ :=
  rfl

theorem hammingDist_embZero {n : ℕ} (q₁ q₂ : Equiv.Perm (Fin n)) :
    hammingDist (embZero q₁) (embZero q₂) = hammingDist q₁ q₂ := by
  unfold hammingDist
  symm
  refine Finset.card_bij (fun x _ => x.succ) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, embZero_succ] at hx ⊢
    exact fun h => hx (Fin.succ_injective _ h)
  · intro x₁ _ x₂ _ hEq
    exact Fin.succ_injective _ hEq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine Fin.cases ?_ ?_ y hy
    · intro h0
      simp at h0
    · intro x hx
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hEq
      exact hx (by simp [hEq])

/-- Project a permutation of `Fin (n + 1)` fixing `0` to `Equiv.Perm (Fin n)`. -/
def projZero {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p 0 = 0) : Equiv.Perm (Fin n) where
  toFun x :=
    (p x.succ).pred (by
      intro h
      have h' : x.succ = 0 := p.injective (h.trans hp.symm)
      exact Fin.succ_ne_zero x h')
  invFun y :=
    (p⁻¹ y.succ).pred (by
      intro h
      have h0 : p⁻¹ 0 = 0 := by
        simpa [hp] using (p.symm_apply_apply 0)
      have h' : y.succ = 0 := p⁻¹.injective (h.trans h0.symm)
      exact Fin.succ_ne_zero y h')
  left_inv x := by
    apply Fin.succ_injective
    simp
  right_inv y := by
    apply Fin.succ_injective
    simp

theorem embZero_projZero {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p 0 = 0) :
    embZero (projZero p hp) = p := by
  ext y
  refine Fin.cases ?_ ?_ y
  · simp [hp]
  · intro x
    simp [projZero]

theorem projZero_embZero {n : ℕ} (q : Equiv.Perm (Fin n)) :
    projZero (embZero q) (embZero_zero q) = q := by
  ext x
  simp [projZero]

theorem hammingDist_projZero {n : ℕ} {p₁ p₂ : Equiv.Perm (Fin (n + 1))}
    (hp₁ : p₁ 0 = 0) (hp₂ : p₂ 0 = 0) :
    hammingDist (projZero p₁ hp₁) (projZero p₂ hp₂) = hammingDist p₁ p₂ := by
  rw [← hammingDist_embZero, embZero_projZero, embZero_projZero]

/-- Explicit bijection between the `(i, v)`-slice of `S_{n+1}` and `S_n`. -/
def sliceEquiv {n : ℕ} (i v : Fin (n + 1)) :
    {p : Equiv.Perm (Fin (n + 1)) // p i = v} ≃ Equiv.Perm (Fin n) where
  toFun p := projZero (shiftToZero i v p.1) ((shiftToZero_apply_zero_iff i v p.1).mpr p.2)
  invFun q :=
    ⟨shiftToZero i v (embZero q),
      (shiftToZero_apply_zero_iff i v _).mp (by
        rw [shiftToZero_involutive i v]
        exact embZero_zero q)⟩
  left_inv p := by
    ext : 1
    simp only
    rw [embZero_projZero, shiftToZero_involutive i v]
  right_inv q := by
    ext x
    have h0 := shiftToZero_involutive i v (embZero q)
    simp [projZero, h0]

theorem hammingDist_sliceEquiv {n : ℕ} (i v : Fin (n + 1))
    (p₁ p₂ : {p : Equiv.Perm (Fin (n + 1)) // p i = v}) :
    hammingDist (sliceEquiv i v p₁) (sliceEquiv i v p₂) = hammingDist p₁.1 p₂.1 := by
  unfold sliceEquiv
  simp only [Equiv.coe_fn_mk]
  rw [hammingDist_projZero, hammingDist_shiftToZero]

/-- Totalized tail projection mapping `slice C i v` into `Equiv.Perm (Fin n)`. -/
def tailMap {n : ℕ} (i v : Fin (n + 1)) (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) :=
  if h : p i = v then sliceEquiv i v ⟨p, h⟩ else 1

theorem hammingDist_tailMap {n : ℕ} {C : Finset (Equiv.Perm (Fin (n + 1)))}
    {i v : Fin (n + 1)} {p q : Equiv.Perm (Fin (n + 1))}
    (hp : p ∈ slice C i v) (hq : q ∈ slice C i v) :
    hammingDist (tailMap i v p) (tailMap i v q) = hammingDist p q := by
  have hpv : p i = v := (mem_slice.mp hp).2
  have hqv : q i = v := (mem_slice.mp hq).2
  simp only [tailMap, hpv, hqv, ↓reduceDIte]
  exact hammingDist_sliceEquiv i v ⟨p, hpv⟩ ⟨q, hqv⟩

theorem tailMap_injOn_slice {n : ℕ} (C : Finset (Equiv.Perm (Fin (n + 1))))
    (i v : Fin (n + 1)) :
    Set.InjOn (tailMap i v) (slice C i v : Set (Equiv.Perm (Fin (n + 1)))) := by
  intro p hp q hq hEq
  have hpv : p i = v := (mem_slice.mp hp).2
  have hqv : q i = v := (mem_slice.mp hq).2
  simp only [tailMap, hpv, hqv, ↓reduceDIte] at hEq
  have hsub : (⟨p, hpv⟩ : {r : Equiv.Perm (Fin (n + 1)) // r i = v}) = ⟨q, hqv⟩ :=
    (sliceEquiv i v).injective hEq
  exact congrArg Subtype.val hsub

theorem card_image_tailMap_slice {n : ℕ} (C : Finset (Equiv.Perm (Fin (n + 1))))
    (i v : Fin (n + 1)) :
    ((slice C i v).image (tailMap i v)).card = (slice C i v).card :=
  Finset.card_image_of_injOn (tailMap_injOn_slice C i v)

theorem isPermCode_image_tailMap_slice {n d : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (i v : Fin (n + 1)) :
    IsPermCode n d ((slice C i v).image (tailMap i v)) := by
  intro p' hp' q' hq' hne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  rw [hammingDist_tailMap hp hq]
  exact hC p (slice_subset C i v hp) q (slice_subset C i v hq) (fun hEq => hne (by rw [hEq]))

/-- Every coordinate-value slice of an `(n + 1, d)`-code has size at most `M(n, d)`. -/
theorem card_slice_le_maxPermCodeCard {n d : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (i v : Fin (n + 1)) :
    (slice C i v).card ≤ maxPermCodeCard n d := by
  rw [← card_image_tailMap_slice C i v]
  exact card_le_maxPermCodeCard (isPermCode_image_tailMap_slice hC i v)

/-- Elementary slice-sum bound: `|C| ≤ (n + 1) * M(n, d)`. -/
theorem card_le_succ_mul_maxPermCodeCard {n d : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C) :
    C.card ≤ (n + 1) * maxPermCodeCard n d := by
  rw [card_eq_sum_slice C 0]
  calc
    ∑ v : Fin (n + 1), (slice C 0 v).card
        ≤ ∑ _v : Fin (n + 1), maxPermCodeCard n d :=
          Finset.sum_le_sum (fun v _ => card_slice_le_maxPermCodeCard hC 0 v)
    _ = (n + 1) * maxPermCodeCard n d := by simp

theorem maxPermCodeCard_succ_le (n d : ℕ) :
    maxPermCodeCard (n + 1) d ≤ (n + 1) * maxPermCodeCard n d :=
  maxPermCodeCard_le_iff.mpr (fun _ hC => card_le_succ_mul_maxPermCodeCard hC)

/-! ### Section 4: Inversion-Slice Symmetry Reduction Lemma -/

theorem slice_image_inv {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :
    slice (C.image Inv.inv) i v = (slice C v i).image Inv.inv := by
  ext q
  simp only [mem_slice, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hpi⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    have := congrArg (fun x => p x) hpi
    simpa using this.symm
  · rintro ⟨p, ⟨hp, hpv⟩, rfl⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    have := congrArg (fun x => p⁻¹ x) hpv
    simpa using this.symm

/-- Exact slice transposition identity under code inversion:
`|slice (C⁻¹) i v| = |slice C v i|`. -/
theorem card_slice_image_inv {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :
    (slice (C.image Inv.inv) i v).card = (slice C v i).card := by
  rw [slice_image_inv, Finset.card_image_of_injective _ inv_injective]

/-- **Inversion-Slice Symmetry Reduction Lemma.**
If every `(n, d)`-code with some slice of size `> k` has cardinality `≤ B`, and `C` is an
`(n, d)`-code with `|C| > B`, then **every** slice `(i, v)` of `C` has size `≤ k`, AND
**every** slice `(i, v)` of `C.image Inv.inv` ALSO has size `≤ k`. -/
theorem inversion_slice_symmetry_reduction {n d k B : ℕ}
    {C : Finset (Equiv.Perm (Fin n))}
    (h_elim : ∀ D : Finset (Equiv.Perm (Fin n)),
      IsPermCode n d D → (∃ i v : Fin n, k < (slice D i v).card) → D.card ≤ B)
    (hC : IsPermCode n d C) (hgt : B < C.card) :
    (∀ i v : Fin n, (slice C i v).card ≤ k) ∧
      (∀ i v : Fin n, (slice (C.image Inv.inv) i v).card ≤ k) := by
  have hC_slices : ∀ i v : Fin n, (slice C i v).card ≤ k := by
    intro i v
    by_contra h
    have hlt : k < (slice C i v).card := by omega
    have hle : C.card ≤ B := h_elim C hC ⟨i, v, hlt⟩
    omega
  refine ⟨hC_slices, ?_⟩
  intro i v
  rw [card_slice_image_inv]
  exact hC_slices v i

/-- **Normalized Inversion-Slice Symmetry Reduction Lemma.**
Strengthened version matching Stage 1–5 of `M(7, 5) ≤ 105`: it suffices to eliminate
`(n + 1, d)`-codes whose `(0, 0)`-slice has size `> k` (using left/right transposition
isometries `shiftToZero i v`). Any code `C` with `|C| > B` then has every slice `(i, v)`
of both `C` and `C.image Inv.inv` bounded by `k`. -/
theorem normalized_inversion_slice_symmetry_reduction {n d k B : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))}
    (h_elim0 : ∀ D : Finset (Equiv.Perm (Fin (n + 1))),
      IsPermCode (n + 1) d D → k < (slice D 0 0).card → D.card ≤ B)
    (hC : IsPermCode (n + 1) d C) (hgt : B < C.card) :
    (∀ i v : Fin (n + 1), (slice C i v).card ≤ k) ∧
      (∀ i v : Fin (n + 1), (slice (C.image Inv.inv) i v).card ≤ k) := by
  refine inversion_slice_symmetry_reduction ?_ hC hgt
  intro D hD ⟨i, v, hlt⟩
  let D' := D.image (shiftToZero i v)
  have hD' : IsPermCode (n + 1) d D' := isPermCode_image_shiftToZero i v hD
  have hslice : k < (slice D' 0 0).card := by
    rw [card_slice_image_shiftToZero]
    exact hlt
  have hle : D'.card ≤ B := h_elim0 D' hD' hslice
  rwa [card_image_shiftToZero] at hle

/-! ### Section 5: Compatibility-Graph Slice Upper Bound Lemma -/

/-- Vertices of the compatibility graph `U_{i,v}(C₀)`: permutations `p` with `p i = v`
at Hamming distance `≥ d` from every codeword in `C₀`. -/
def compatVerts {n : ℕ} (d : ℕ) (C₀ : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p => p i = v ∧ ∀ q ∈ C₀, d ≤ hammingDist p q)

/-- Vertex subtype of the compatibility graph `U_{i,v}(C₀)`. -/
abbrev CompatVert {n : ℕ} (d : ℕ) (C₀ : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :=
  {p : Equiv.Perm (Fin n) // p ∈ compatVerts d C₀ i v}

/-- The compatibility graph `U_{i,v}(C₀)`: vertices are permutations `p` with `p i = v`
compatible with `C₀`, and two distinct vertices are adjacent iff their Hamming distance is
at least `d`. -/
def compatGraph {n : ℕ} (d : ℕ) (C₀ : Finset (Equiv.Perm (Fin n))) (i v : Fin n) :
    SimpleGraph (CompatVert d C₀ i v) where
  Adj p q := p.1 ≠ q.1 ∧ d ≤ hammingDist p.1 q.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem slice_subset_compatVerts {n d : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) {i v₀ v : Fin n} (hv : v ≠ v₀) :
    slice C i v ⊆ compatVerts d (slice C i v₀) i v := by
  intro p hp
  rcases mem_slice.mp hp with ⟨hpC, hpv⟩
  simp only [compatVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hpv, ?_⟩
  intro q hq
  rcases mem_slice.mp hq with ⟨hqC, hqv₀⟩
  have hpq : p ≠ q := by
    intro hEq
    exact hv (hpv.symm.trans ((congrArg (fun r : Equiv.Perm (Fin n) => r i) hEq).trans hqv₀))
  exact hC p hpC q hqC hpq

/-- Lift `slice C i v` (`v ≠ v₀`) into a `Finset` of vertices of `compatGraph d (slice C i v₀) i v`. -/
def sliceSub {n d : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) (i : Fin n) {v₀ v : Fin n} (hv : v ≠ v₀) :
    Finset (CompatVert d (slice C i v₀) i v) :=
  (slice C i v).attach.map
    ⟨fun p => ⟨p.1, slice_subset_compatVerts hC hv p.2⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

theorem card_sliceSub {n d : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) (i : Fin n) {v₀ v : Fin n} (hv : v ≠ v₀) :
    (sliceSub hC i hv).card = (slice C i v).card := by
  simp [sliceSub]

/-- For every `v ≠ v₀`, `slice C i v` forms a clique in the compatibility graph
`compatGraph d (slice C i v₀) i v`. -/
theorem sliceSub_isClique {n d : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) (i : Fin n) {v₀ v : Fin n} (hv : v ≠ v₀) :
    (compatGraph d (slice C i v₀) i v).IsClique (sliceSub hC i hv : Set _) := by
  intro p hp q hq hpq
  simp only [Finset.mem_coe, sliceSub, Finset.mem_map, Finset.mem_attach, true_and] at hp hq
  rcases hp with ⟨⟨p₀, hp₀⟩, rfl⟩
  rcases hq with ⟨⟨q₀, hq₀⟩, rfl⟩
  have hne : p₀ ≠ q₀ := fun h => hpq (Subtype.ext h)
  exact ⟨hne, hC p₀ (slice_subset C i v hp₀) q₀ (slice_subset C i v hq₀) hne⟩

theorem card_slice_le_cliqueNum {n d : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : IsPermCode n d C) (i : Fin n) {v₀ v : Fin n} (hv : v ≠ v₀) :
    (slice C i v).card ≤ (compatGraph d (slice C i v₀) i v).cliqueNum := by
  rw [← card_sliceSub hC i hv]
  exact (sliceSub_isClique hC i hv).card_le_cliqueNum

theorem card_slice_le_min_smax_cliqueNum {n d s_max : ℕ}
    {C : Finset (Equiv.Perm (Fin n))} (hC : IsPermCode n d C)
    (i : Fin n) {v₀ v : Fin n} (hv : v ≠ v₀) (hs : (slice C i v).card ≤ s_max) :
    (slice C i v).card ≤ min s_max (compatGraph d (slice C i v₀) i v).cliqueNum :=
  le_min hs (card_slice_le_cliqueNum hC i hv)

/-- **Compatibility-Graph Slice Upper Bound Lemma (exact `cliqueNum` form).**
Fixing `C₀ = slice C 0 0`, if every other slice `slice C 0 v` (`v ≠ 0`) has size `≤ s_max`,
then
`C.card ≤ (slice C 0 0).card + ∑ v ≠ 0, min s_max (compatGraph d (slice C 0 0) 0 v).cliqueNum`. -/
theorem compat_graph_slice_upper_bound_cliqueNum {n d s_max : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (hs : ∀ v : Fin (n + 1), v ≠ 0 → (slice C 0 v).card ≤ s_max) :
    C.card ≤ (slice C 0 0).card +
      ∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)),
        min s_max (compatGraph d (slice C 0 0) 0 v).cliqueNum := by
  rw [card_eq_sum_slice C 0]
  rw [← Finset.add_sum_erase Finset.univ (fun v : Fin (n + 1) => (slice C 0 v).card)
    (Finset.mem_univ (0 : Fin (n + 1)))]
  refine Nat.add_le_add_left ?_ _
  refine Finset.sum_le_sum ?_
  intro v hv
  have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
  exact card_slice_le_min_smax_cliqueNum hC 0 hv0 (hs v hv0)

/-- **Compatibility-Graph Slice Upper Bound Lemma (general certified-bound form).**
Given any per-slice upper bound `bound v` dominating the clique number of `U_v(slice C 0 0)`
(e.g., from an exact MaxClique / branch-and-bound / coloring certificate),
`C.card ≤ (slice C 0 0).card + ∑ v ≠ 0, min s_max (bound v)`. -/
theorem compat_graph_slice_upper_bound {n d s_max : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (hs : ∀ v : Fin (n + 1), v ≠ 0 → (slice C 0 v).card ≤ s_max)
    (bound : Fin (n + 1) → ℕ)
    (hbound : ∀ v : Fin (n + 1), v ≠ 0 →
      (compatGraph d (slice C 0 0) 0 v).cliqueNum ≤ bound v) :
    C.card ≤ (slice C 0 0).card +
      ∑ v ∈ Finset.univ.erase (0 : Fin (n + 1)), min s_max (bound v) := by
  refine (compat_graph_slice_upper_bound_cliqueNum hC hs).trans ?_
  refine Nat.add_le_add_left ?_ _
  refine Finset.sum_le_sum ?_
  intro v hv
  have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
  exact min_le_min_left s_max (hbound v hv0)

/-- Specialization to `(n, d) = (7, 5)` combining the normalized inversion-slice symmetry
reduction and the compatibility-graph slice upper bound. -/
theorem m75_slice_decomposition_bound {k B : ℕ}
    {C : Finset (Equiv.Perm (Fin 7))}
    (h_elim0 : ∀ D : Finset (Equiv.Perm (Fin 7)),
      IsPermCode 7 5 D → k < (slice D 0 0).card → D.card ≤ B)
    (hC : IsPermCode 7 5 C) (hgt : B < C.card)
    (bound : Fin 7 → ℕ)
    (hbound : ∀ v : Fin 7, v ≠ 0 →
      (compatGraph 5 (slice C 0 0) 0 v).cliqueNum ≤ bound v) :
    (∀ i v : Fin 7, (slice C i v).card ≤ k) ∧
      (∀ i v : Fin 7, (slice (C.image Inv.inv) i v).card ≤ k) ∧
      C.card ≤ (slice C 0 0).card +
        ∑ v ∈ Finset.univ.erase (0 : Fin 7), min k (bound v) := by
  obtain ⟨hC_slices, hInv_slices⟩ :=
    normalized_inversion_slice_symmetry_reduction h_elim0 hC hgt
  refine ⟨hC_slices, hInv_slices, ?_⟩
  exact compat_graph_slice_upper_bound hC (fun v _ => hC_slices 0 v) bound hbound


/-! ### Section 6: Pure-Kernel Lower Bound `78 ≤ M(7, 5)` -/

/-- Compact 7-entry tuple representing a permutation of `Fin 7` for kernel reduction. -/
structure Row7 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ

def Row7.evalNat (r : Row7) : ℕ → ℕ
  | 0 => r.a0
  | 1 => r.a1
  | 2 => r.a2
  | 3 => r.a3
  | 4 => r.a4
  | 5 => r.a5
  | _ => r.a6

def Row7.isLt7 (r : Row7) : Bool :=
  decide (r.a0 < 7) && decide (r.a1 < 7) && decide (r.a2 < 7) &&
  decide (r.a3 < 7) && decide (r.a4 < 7) && decide (r.a5 < 7) &&
  decide (r.a6 < 7)

def Row7.toList (r : Row7) : List ℕ := [r.a0, r.a1, r.a2, r.a3, r.a4, r.a5, r.a6]

def Row7.isDistinct (r : Row7) : Bool := decide r.toList.Nodup

def Row7.isValid (r : Row7) : Bool := r.isLt7 && r.isDistinct

def Row7.dist (r s : Row7) : ℕ :=
  (if r.a0 == s.a0 then 0 else 1) +
  (if r.a1 == s.a1 then 0 else 1) +
  (if r.a2 == s.a2 then 0 else 1) +
  (if r.a3 == s.a3 then 0 else 1) +
  (if r.a4 == s.a4 then 0 else 1) +
  (if r.a5 == s.a5 then 0 else 1) +
  (if r.a6 == s.a6 then 0 else 1)

theorem Row7.toList_length (r : Row7) : r.toList.length = 7 := rfl

theorem Row7.getElem_toList (r : Row7) (i : Fin 7) :
    r.toList[i.1]'(by rw [Row7.toList_length]; exact i.2) = r.evalNat i.1 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem Row7.evalNat_lt {r : Row7} (h : r.isValid = true) (i : Fin 7) :
    r.evalNat i.1 < 7 := by
  simp only [Row7.isValid, Row7.isLt7, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6

def Row7.eval (r : Row7) (h : r.isValid = true) (i : Fin 7) : Fin 7 :=
  ⟨r.evalNat i.1, Row7.evalNat_lt h i⟩

theorem Row7.eval_injective (r : Row7) (h : r.isValid = true) :
    Function.Injective (r.eval h) := by
  have hnodup : r.toList.Nodup := by
    simp only [Row7.isValid, Row7.isDistinct, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  intro i j hij
  have hval : r.evalNat i.1 = r.evalNat j.1 := congrArg Fin.val hij
  rw [← Row7.getElem_toList r i, ← Row7.getElem_toList r j] at hval
  have heq := (List.Nodup.getElem_inj_iff hnodup).mp hval
  exact Fin.ext heq

noncomputable def Row7.toPerm (r : Row7) (h : r.isValid = true) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (r.eval h) (Finite.injective_iff_bijective.mp (r.eval_injective h))

@[simp]
theorem Row7.toPerm_apply (r : Row7) (h : r.isValid = true) (i : Fin 7) :
    r.toPerm h i = r.eval h i :=
  rfl

theorem hammingDist_fin7_eq (p q : Equiv.Perm (Fin 7)) :
    hammingDist p q =
      (if p 0 = q 0 then 0 else 1) + (if p 1 = q 1 then 0 else 1) +
      (if p 2 = q 2 then 0 else 1) + (if p 3 = q 3 then 0 else 1) +
      (if p 4 = q 4 then 0 else 1) + (if p 5 = q 5 then 0 else 1) +
      (if p 6 = q 6 then 0 else 1) := by
  unfold hammingDist
  rw [Finset.card_filter]
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, ne_eq, ite_not]
  omega

private theorem ite_beq_nat (a b : ℕ) :
    (if a = b then 0 else 1) = (if (a == b) = true then 0 else 1) := by
  by_cases h : a = b <;> simp [h]

theorem hammingDist_toPerm (r s : Row7) (hr : r.isValid = true) (hs : s.isValid = true) :
    hammingDist (r.toPerm hr) (s.toPerm hs) = Row7.dist r s := by
  rw [hammingDist_fin7_eq]
  simp only [Row7.toPerm_apply, Row7.eval, Fin.ext_iff, ite_beq_nat]
  rfl

def checkAllValid : List Row7 → Bool
  | [] => true
  | r :: rs => r.isValid && checkAllValid rs

def checkDistFrom (r : Row7) : List Row7 → Bool
  | [] => true
  | s :: ss => decide (5 ≤ Row7.dist r s) && checkDistFrom r ss

def checkPairwiseDist : List Row7 → Bool
  | [] => true
  | r :: rs => checkDistFrom r rs && checkPairwiseDist rs

noncomputable def rowsToPerms : (L : List Row7) → checkAllValid L = true → List (Equiv.Perm (Fin 7))
  | [], _ => []
  | r :: rs, h =>
    r.toPerm (Bool.and_eq_true_iff.mp h).1 :: rowsToPerms rs (Bool.and_eq_true_iff.mp h).2

theorem rowsToPerms_length (L : List Row7) (hval : checkAllValid L = true) :
    (rowsToPerms L hval).length = L.length := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    simp [rowsToPerms, ih]

theorem checkDistFrom_sound (r : Row7) (hr : r.isValid = true)
    (L : List Row7) (hval : checkAllValid L = true) (hd : checkDistFrom r L = true) :
    ∀ q ∈ rowsToPerms L hval, 5 ≤ hammingDist (r.toPerm hr) q := by
  induction L with
  | nil =>
    intro q hq
    simp [rowsToPerms] at hq
  | cons s ss ih =>
    have hd' := Bool.and_eq_true_iff.mp hd
    have hval' := Bool.and_eq_true_iff.mp hval
    intro q hq
    simp only [rowsToPerms, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [hammingDist_toPerm]
      exact of_decide_eq_true hd'.1
    · exact ih hval'.2 hd'.2 q hq

theorem rowsToPerms_nodup_and_code (L : List Row7)
    (hval : checkAllValid L = true) (hdist : checkPairwiseDist L = true) :
    (rowsToPerms L hval).Nodup ∧ IsPermCode 7 5 (rowsToPerms L hval).toFinset := by
  induction L with
  | nil =>
    refine ⟨List.nodup_nil, ?_⟩
    intro p hp
    simp [rowsToPerms] at hp
  | cons r rs ih =>
    have hval' := Bool.and_eq_true_iff.mp hval
    have hdist' := Bool.and_eq_true_iff.mp hdist
    obtain ⟨hnodup_rs, hcode_rs⟩ := ih hval'.2 hdist'.2
    have hfrom := checkDistFrom_sound r hval'.1 rs hval'.2 hdist'.1
    have hnotmem : r.toPerm hval'.1 ∉ rowsToPerms rs hval'.2 := by
      intro hmem
      have h5 := hfrom _ hmem
      rw [hammingDist_self] at h5
      omega
    refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnodup_rs⟩, ?_⟩
    intro p hp q hq hpq
    simp only [rowsToPerms, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hp hq
    rcases hp with rfl | hp
    · rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact hfrom q hq
    · rcases hq with rfl | hq
      · rw [hammingDist_comm]
        exact hfrom p hp
      · exact hcode_rs p (List.mem_toFinset.mpr hp) q (List.mem_toFinset.mpr hq) hpq

theorem exists_permCode_of_rows (L : List Row7)
    (hval : checkAllValid L = true) (hdist : checkPairwiseDist L = true) :
    ∃ C : Finset (Equiv.Perm (Fin 7)), IsPermCode 7 5 C ∧ C.card = L.length := by
  obtain ⟨hnodup, hcode⟩ := rowsToPerms_nodup_and_code L hval hdist
  refine ⟨(rowsToPerms L hval).toFinset, hcode, ?_⟩
  rw [List.toFinset_card_of_nodup hnodup, rowsToPerms_length]

/-- Explicit 78-codeword `(7, 5)`-permutation code from `best_subgroup_m75.txt`. -/
def m75Code78Rows : List Row7 := [
  ⟨0, 1, 3, 5, 6, 2, 4⟩,
  ⟨0, 5, 2, 6, 1, 4, 3⟩,
  ⟨1, 2, 4, 3, 6, 0, 5⟩,
  ⟨1, 3, 0, 6, 2, 5, 4⟩,
  ⟨2, 0, 5, 4, 6, 1, 3⟩,
  ⟨2, 4, 1, 6, 0, 3, 5⟩,
  ⟨3, 0, 1, 2, 5, 6, 4⟩,
  ⟨4, 1, 2, 0, 3, 6, 5⟩,
  ⟨5, 2, 0, 1, 4, 6, 3⟩,
  ⟨0, 2, 1, 3, 5, 4, 6⟩,
  ⟨1, 0, 2, 4, 3, 5, 6⟩,
  ⟨2, 1, 0, 5, 4, 3, 6⟩,
  ⟨0, 2, 5, 6, 4, 3, 1⟩,
  ⟨0, 3, 1, 5, 4, 6, 2⟩,
  ⟨1, 0, 3, 6, 5, 4, 2⟩,
  ⟨1, 4, 2, 3, 5, 6, 0⟩,
  ⟨2, 1, 4, 6, 3, 5, 0⟩,
  ⟨2, 5, 0, 4, 3, 6, 1⟩,
  ⟨3, 1, 0, 4, 6, 5, 2⟩,
  ⟨4, 2, 1, 5, 6, 3, 0⟩,
  ⟨5, 0, 2, 3, 6, 4, 1⟩,
  ⟨0, 2, 6, 4, 3, 1, 5⟩,
  ⟨0, 6, 1, 4, 2, 5, 3⟩,
  ⟨1, 0, 6, 5, 4, 2, 3⟩,
  ⟨1, 6, 2, 5, 0, 3, 4⟩,
  ⟨2, 1, 6, 3, 5, 0, 4⟩,
  ⟨2, 6, 0, 3, 1, 4, 5⟩,
  ⟨6, 0, 2, 1, 4, 3, 5⟩,
  ⟨6, 1, 0, 2, 5, 4, 3⟩,
  ⟨6, 2, 1, 0, 3, 5, 4⟩,
  ⟨0, 3, 4, 2, 6, 5, 1⟩,
  ⟨1, 4, 5, 0, 6, 3, 2⟩,
  ⟨2, 5, 3, 1, 6, 4, 0⟩,
  ⟨3, 2, 5, 4, 1, 6, 0⟩,
  ⟨3, 4, 0, 6, 5, 2, 1⟩,
  ⟨4, 0, 3, 5, 2, 6, 1⟩,
  ⟨4, 5, 1, 6, 3, 0, 2⟩,
  ⟨5, 1, 4, 3, 0, 6, 2⟩,
  ⟨5, 3, 2, 6, 4, 1, 0⟩,
  ⟨0, 4, 3, 2, 1, 6, 5⟩,
  ⟨1, 5, 4, 0, 2, 6, 3⟩,
  ⟨2, 3, 5, 1, 0, 6, 4⟩,
  ⟨3, 0, 4, 6, 2, 1, 5⟩,
  ⟨3, 5, 2, 0, 6, 1, 4⟩,
  ⟨4, 1, 5, 6, 0, 2, 3⟩,
  ⟨4, 3, 0, 1, 6, 2, 5⟩,
  ⟨5, 2, 3, 6, 1, 0, 4⟩,
  ⟨5, 4, 1, 2, 6, 0, 3⟩,
  ⟨0, 5, 6, 1, 2, 3, 4⟩,
  ⟨1, 3, 6, 2, 0, 4, 5⟩,
  ⟨2, 4, 6, 0, 1, 5, 3⟩,
  ⟨3, 6, 1, 0, 4, 2, 5⟩,
  ⟨4, 6, 2, 1, 5, 0, 3⟩,
  ⟨5, 6, 0, 2, 3, 1, 4⟩,
  ⟨6, 0, 5, 3, 1, 2, 4⟩,
  ⟨6, 1, 3, 4, 2, 0, 5⟩,
  ⟨6, 2, 4, 5, 0, 1, 3⟩,
  ⟨0, 6, 5, 1, 3, 4, 2⟩,
  ⟨1, 6, 3, 2, 4, 5, 0⟩,
  ⟨2, 6, 4, 0, 5, 3, 1⟩,
  ⟨3, 1, 6, 5, 2, 4, 0⟩,
  ⟨4, 2, 6, 3, 0, 5, 1⟩,
  ⟨5, 0, 6, 4, 1, 3, 2⟩,
  ⟨6, 3, 1, 4, 5, 2, 0⟩,
  ⟨6, 4, 2, 5, 3, 0, 1⟩,
  ⟨6, 5, 0, 3, 4, 1, 2⟩,
  ⟨3, 5, 4, 1, 0, 2, 6⟩,
  ⟨4, 3, 5, 2, 1, 0, 6⟩,
  ⟨5, 4, 3, 0, 2, 1, 6⟩,
  ⟨3, 5, 6, 2, 4, 0, 1⟩,
  ⟨3, 6, 4, 5, 1, 0, 2⟩,
  ⟨4, 3, 6, 0, 5, 1, 2⟩,
  ⟨4, 6, 5, 3, 2, 1, 0⟩,
  ⟨5, 4, 6, 1, 3, 2, 0⟩,
  ⟨5, 6, 3, 4, 0, 2, 1⟩,
  ⟨6, 3, 5, 0, 2, 4, 1⟩,
  ⟨6, 4, 3, 1, 0, 5, 2⟩,
  ⟨6, 5, 4, 2, 1, 3, 0⟩
]

private theorem m75Code78Rows_valid : checkAllValid m75Code78Rows = true := rfl

private theorem m75Code78Rows_dist : checkPairwiseDist m75Code78Rows = true := rfl

/-- Pure-kernel formal proof of the lower bound `78 ≤ M(7, 5)` (zero `native_decide`). -/
theorem m75_lower_bound_78 : 78 ≤ maxPermCodeCard 7 5 := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_permCode_of_rows m75Code78Rows m75Code78Rows_valid m75Code78Rows_dist
  have hlen : m75Code78Rows.length = 78 := rfl
  rw [hlen] at hcard
  rw [← hcard]
  exact card_le_maxPermCodeCard hC

/-! ### Section 7: Formal Clique-Splitting Upper Bound Lemma -/

theorem slice_sdiff_subset_compatVerts_union {n d : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    {v : Fin (n + 1)} (hv0 : v ≠ 0) {Q : Finset (Equiv.Perm (Fin (n + 1)))}
    (hQ : Q ⊆ slice C 0 v) :
    slice C 0 v \ Q ⊆ compatVerts d (slice C 0 0 ∪ Q) 0 v := by
  intro p hp
  rcases Finset.mem_sdiff.mp hp with ⟨hpv, hpQ⟩
  rcases mem_slice.mp hpv with ⟨hpC, hp0⟩
  simp only [compatVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hp0, ?_⟩
  intro q hq
  rcases Finset.mem_union.mp hq with hq0 | hqQ
  · rcases mem_slice.mp hq0 with ⟨hqC, hq_at0⟩
    have hpq : p ≠ q := by
      intro hEq
      exact hv0 (hp0.symm.trans ((congrArg (fun r : Equiv.Perm (Fin (n + 1)) => r 0) hEq).trans hq_at0))
    exact hC p hpC q hqC hpq
  · have hqC : q ∈ C := slice_subset C 0 v (hQ hqQ)
    have hpq : p ≠ q := fun hEq => hpQ (hEq ▸ hqQ)
    exact hC p hpC q hqC hpq

theorem slice_other_subset_compatVerts_union {n d : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    {v w : Fin (n + 1)} (hw0 : w ≠ 0) (hwv : w ≠ v)
    {Q : Finset (Equiv.Perm (Fin (n + 1)))} (hQ : Q ⊆ slice C 0 v) :
    slice C 0 w ⊆ compatVerts d (slice C 0 0 ∪ Q) 0 w := by
  intro p hp
  rcases mem_slice.mp hp with ⟨hpC, hp0⟩
  simp only [compatVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hp0, ?_⟩
  intro q hq
  rcases Finset.mem_union.mp hq with hq0 | hqQ
  · rcases mem_slice.mp hq0 with ⟨hqC, hq_at0⟩
    have hpq : p ≠ q := by
      intro hEq
      exact hw0 (hp0.symm.trans ((congrArg (fun r : Equiv.Perm (Fin (n + 1)) => r 0) hEq).trans hq_at0))
    exact hC p hpC q hqC hpq
  · rcases mem_slice.mp (hQ hqQ) with ⟨hqC, hq_atv⟩
    have hpq : p ≠ q := by
      intro hEq
      exact hwv (hp0.symm.trans ((congrArg (fun r : Equiv.Perm (Fin (n + 1)) => r 0) hEq).trans hq_atv))
    exact hC p hpC q hqC hpq

/-- Helper: any subset `A ⊆ C` contained in `compatVerts d C₀ 0 w` has cardinality at most
`(compatGraph d C₀ 0 w).cliqueNum`. -/
theorem card_le_cliqueNum_of_subset_compatVerts {n d : ℕ}
    {C C₀ A : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (hAC : A ⊆ C) {w : Fin (n + 1)} (hA : A ⊆ compatVerts d C₀ 0 w) :
    A.card ≤ (compatGraph d C₀ 0 w).cliqueNum := by
  let A_sub : Finset (CompatVert d C₀ 0 w) :=
    A.attach.map ⟨fun p => ⟨p.1, hA p.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  have hcard : A_sub.card = A.card := by simp [A_sub]
  have hclq : (compatGraph d C₀ 0 w).IsClique (A_sub : Set _) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, A_sub, Finset.mem_map, Finset.mem_attach, true_and] at hp hq
    rcases hp with ⟨⟨p₀, hp₀⟩, rfl⟩
    rcases hq with ⟨⟨q₀, hq₀⟩, rfl⟩
    have hne : p₀ ≠ q₀ := fun h => hpq (Subtype.ext h)
    exact ⟨hne, hC p₀ (hAC hp₀) q₀ (hAC hq₀) hne⟩
  rw [← hcard]
  exact hclq.card_le_cliqueNum

/-- **Clique-Extension Residual Slice Upper Bound.**
Given a slice `v ≠ 0` and any subset `Q ⊆ slice C 0 v`, every residual vertex in `slice C 0 v \ Q`
and every vertex in `slice C 0 w` (`w ≠ 0, v`) must lie in `compatGraph d (slice C 0 0 ∪ Q) 0 ·`,
giving the exact residual bound used after branching on a clique `Q`. -/
theorem clique_extension_slice_upper_bound {n d s_max : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (hs : ∀ w : Fin (n + 1), w ≠ 0 → (slice C 0 w).card ≤ s_max)
    {v : Fin (n + 1)} (hv0 : v ≠ 0) {Q : Finset (Equiv.Perm (Fin (n + 1)))}
    (hQ : Q ⊆ slice C 0 v) :
    C.card ≤ (slice C 0 0).card +
      min s_max (Q.card + (compatGraph d (slice C 0 0 ∪ Q) 0 v).cliqueNum) +
      ∑ w ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase v,
        min s_max (compatGraph d (slice C 0 0 ∪ Q) 0 w).cliqueNum := by
  have hv_mem : v ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
    Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩
  rw [card_eq_sum_slice C 0]
  rw [← Finset.add_sum_erase Finset.univ (fun w : Fin (n + 1) => (slice C 0 w).card)
    (Finset.mem_univ (0 : Fin (n + 1)))]
  rw [← Finset.add_sum_erase (Finset.univ.erase (0 : Fin (n + 1)))
    (fun w : Fin (n + 1) => (slice C 0 w).card) hv_mem]
  rw [← Nat.add_assoc]
  have hv_bound : (slice C 0 v).card ≤
      min s_max (Q.card + (compatGraph d (slice C 0 0 ∪ Q) 0 v).cliqueNum) := by
    refine le_min (hs v hv0) ?_
    have hsplit_v : (slice C 0 v).card = Q.card + (slice C 0 v \ Q).card := by
      have hsub := Finset.card_sdiff_add_card_eq_card hQ
      omega
    rw [hsplit_v]
    refine Nat.add_le_add_left ?_ _
    exact card_le_cliqueNum_of_subset_compatVerts hC
      ((Finset.sdiff_subset).trans (slice_subset C 0 v))
      (slice_sdiff_subset_compatVerts_union hC hv0 hQ)
  have hw_bound :
      ∑ w ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase v, (slice C 0 w).card ≤
        ∑ w ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase v,
          min s_max (compatGraph d (slice C 0 0 ∪ Q) 0 w).cliqueNum := by
    refine Finset.sum_le_sum ?_
    intro w hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    exact le_min (hs w hw0) (card_le_cliqueNum_of_subset_compatVerts hC
      (slice_subset C 0 w) (slice_other_subset_compatVerts_union hC hw0 hwv hQ))
  omega

/-- **Clique-Splitting Upper Bound Lemma (exact Stages 2, 3, and 4b reduction).**
Given an `(n + 1, d)`-code `C` with all non-zero slices bounded by `s_max`, a subset
`S ⊆ {1..n}` of slices, and per-slice thresholds `t : Fin (n + 1) → ℕ`:
if for every `v ∈ S` and every `t v`-clique `Q` in `U_v(C₀)` the residual slice-sum
bound is at most `B`, then EITHER `|C| ≤ B` OR every `v ∈ S` satisfies `|C_v| ≤ t v - 1`
(and consequently `|C| ≤ |C₀| + ∑_{v ∈ S} (t v - 1) + ∑_{v ∉ S, v ≠ 0} min(s_max, ω(U_v))`). -/
theorem clique_split_slice_upper_bound {n d s_max B : ℕ}
    {C : Finset (Equiv.Perm (Fin (n + 1)))} (hC : IsPermCode (n + 1) d C)
    (hs : ∀ v : Fin (n + 1), v ≠ 0 → (slice C 0 v).card ≤ s_max)
    (S : Finset (Fin (n + 1))) (hS0 : (0 : Fin (n + 1)) ∉ S)
    (t : Fin (n + 1) → ℕ)
    (hsplit : ∀ v ∈ S, ∀ (Q : Finset (CompatVert d (slice C 0 0) 0 v)),
      (compatGraph d (slice C 0 0) 0 v).IsNClique (t v) Q →
      (slice C 0 0).card +
        min s_max (t v + (compatGraph d (slice C 0 0 ∪ Q.image Subtype.val) 0 v).cliqueNum) +
        ∑ w ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase v,
          min s_max (compatGraph d (slice C 0 0 ∪ Q.image Subtype.val) 0 w).cliqueNum ≤ B) :
    C.card ≤ B ∨
      ((∀ v ∈ S, (slice C 0 v).card ≤ t v - 1) ∧
        C.card ≤ (slice C 0 0).card +
          ∑ v ∈ S, (t v - 1) +
          ∑ v ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S,
            min s_max (compatGraph d (slice C 0 0) 0 v).cliqueNum) := by
  by_cases hex : ∃ v ∈ S, t v ≤ (slice C 0 v).card
  · left
    rcases hex with ⟨v, hvS, htv⟩
    have hv0 : v ≠ 0 := fun h => hS0 (h ▸ hvS)
    have hcard_sub : t v ≤ (sliceSub hC 0 hv0).card := by
      rw [card_sliceSub]
      exact htv
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hcard_sub
    have hQclique : (compatGraph d (slice C 0 0) 0 v).IsNClique (t v) Q := by
      refine ⟨?_, hQcard⟩
      exact (sliceSub_isClique hC 0 hv0).subset (Finset.coe_subset.mpr hQsub)
    let Q_perm : Finset (Equiv.Perm (Fin (n + 1))) := Q.image Subtype.val
    have hQ_perm_sub : Q_perm ⊆ slice C 0 v := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hq' := hQsub hq
      simp only [sliceSub, Finset.mem_map, Finset.mem_attach, true_and] at hq'
      rcases hq' with ⟨⟨p₀, hp₀⟩, hEq⟩
      cases hEq
      exact hp₀
    have hQ_perm_card : Q_perm.card = t v := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hQcard]
    have hres := clique_extension_slice_upper_bound hC hs hv0 hQ_perm_sub
    rw [hQ_perm_card] at hres
    exact hres.trans (hsplit v hvS Q hQclique)
  · right
    simp only [not_exists, not_and, not_le] at hex
    have hle : ∀ v ∈ S, (slice C 0 v).card ≤ t v - 1 := by
      intro v hv
      have hlt := hex v hv
      omega
    refine ⟨hle, ?_⟩
    have hS_sub : S ⊆ Finset.univ.erase (0 : Fin (n + 1)) := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨fun h => hS0 (h ▸ hv), Finset.mem_univ v⟩
    rw [card_eq_sum_slice C 0]
    rw [← Finset.add_sum_erase Finset.univ (fun v : Fin (n + 1) => (slice C 0 v).card)
      (Finset.mem_univ (0 : Fin (n + 1)))]
    rw [← Finset.sum_sdiff hS_sub]
    have hsum1 : ∑ v ∈ S, (slice C 0 v).card ≤ ∑ v ∈ S, (t v - 1) :=
      Finset.sum_le_sum (fun v hv => hle v hv)
    have hsum2 :
        ∑ v ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S, (slice C 0 v).card ≤
          ∑ v ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S,
            min s_max (compatGraph d (slice C 0 0) 0 v).cliqueNum := by
      refine Finset.sum_le_sum ?_
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
      exact card_slice_le_min_smax_cliqueNum hC 0 hv0 (hs v hv0)
    omega

end PermCodeM75
