module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# Exact Interval Threshold for Uniformly Distributed Prime-Product Sets with Unique Overlap

We completely resolve MathOverflow question 449542 (posed by Itay): given distinct primes `p` and
`q`, determine the largest natural number `N = N(p, q)` such that every subset
`A ⊆ {0, 1, ..., N}` of cardinality `p * q` containing `0` and uniformly distributed modulo `p` and
modulo `q` admits a point `x` and a unique `a₀ ∈ A` satisfying `x - a ∈ A - A` for every
`a ∈ A \ {a₀}`.

Writing `r = min p q < s = max p q`, we prove that `N(p, q)` is given for all distinct primes by:
* `3 * s - 1` when `r = 2`;
* `143 = (3 * r + 1) * s / 2` for the unique sporadic pair `(r, s) = (7, 13)`;
* `(3 * r + 1) * s / 2 - 1` for the two infinite exceptional families `r ≥ 5, s = 3 * r - 2` and
  `r ≥ 5, 2 * s = 3 * r + 1`;
* `(3 * r + 1) * s / 2 - 2` for all remaining odd prime pairs `3 ≤ r < s` (including all `r = 3`).

We further prove that the threshold is identical when `x` is restricted to `ℕ` and under the
equivalent formulation that some `x ∈ ℤ` is covered by a unique translate of `A` disjoint from `A`.
-/

namespace Mathoverflow449542

/-- A finite set `A ⊆ {0, ..., N}` of natural numbers is admissible for `(p, q)` if `0 ∈ A`,
`|A| = p * q`, every residue class modulo `p` contains `q` elements of `A`, and every residue class
modulo `q` contains `p` elements of `A`. -/
def IsUniformPrimeSet (p q N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a ≤ N) ∧ 0 ∈ A ∧ A.card = p * q ∧
    (∀ r < p, (A.filter (fun a => a % p = r)).card = q) ∧
    (∀ r < q, (A.filter (fun a => a % q = r)).card = p)

/-- A finite set `A ⊆ ℕ` has the unique-overlap property if there exist `x : ℤ` and a unique
`a₀ ∈ A` such that `x - a ∈ A - A` for every `a ∈ A \ {a₀}`. -/
def HasUniqueOverlapPoint (A : Finset ℕ) : Prop :=
  ∃ x : ℤ, ∃! a₀ : ℕ, a₀ ∈ A ∧
    ∀ a ∈ A, a ≠ a₀ → ∃ b ∈ A, ∃ c ∈ A, x - (a : ℤ) = (b : ℤ) - (c : ℤ)

/-- Strengthened unique-overlap property in which the witness `x` is required to belong to `ℕ`. -/
def HasUniqueNatOverlapPoint (A : Finset ℕ) : Prop :=
  ∃ x : ℕ, ∃! a₀ : ℕ, a₀ ∈ A ∧
    ∀ a ∈ A, a ≠ a₀ → ∃ b ∈ A, ∃ c ∈ A, (x : ℤ) - (a : ℤ) = (b : ℤ) - (c : ℤ)

/-- Equivalent disjoint-translate covering property: there exist `x : ℤ` and a unique shift `t : ℤ`
such that `x ∈ t + A` and `(t + A) ∩ A = ∅`. -/
def HasUniqueDisjointTranslateCover (A : Finset ℕ) : Prop :=
  ∃ x : ℤ, ∃! t : ℤ,
    (∃ a₀ ∈ A, t + (a₀ : ℤ) = x) ∧
      ∀ a ∈ A, ∀ b ∈ A, t + (a : ℤ) ≠ (b : ℤ)

/-- Ordered odd prime pairs `(r, s)` belonging to the two infinite exceptional families where
`N(r, s)` jumps by `+1` over the generic value `(3 * r + 1) * s / 2 - 2`. -/
def IsExceptionalPlusOnePair (r s : ℕ) : Prop :=
  5 ≤ r ∧ (s = 3 * r - 2 ∨ 2 * s = 3 * r + 1)

/-- Closed-form value of the largest interval endpoint `N(p, q)` for distinct primes `p` and `q`. -/
def maxOverlapInterval (p q : ℕ) : ℕ :=
  let r := min p q
  let s := max p q
  if r = 2 then 3 * s - 1
  else if r = 7 ∧ s = 13 then 143
  else if 5 ≤ r ∧ (s = 3 * r - 2 ∨ 2 * s = 3 * r + 1) then (3 * r + 1) * s / 2 - 1
  else (3 * r + 1) * s / 2 - 2

private lemma leRfl {a b : ℕ} (h : a - b = 0) : a ≤ b := Nat.sub_eq_zero_iff_le.1 h

private def holdProp (P : Prop) : Prop := P

private lemma add_succ_eq_succ_add (j k : ℕ) : j + (k + 1) = j + 1 + k := by
  rw [← Nat.add_assoc, Nat.add_right_comm]

private lemma odd_add_one_mod {p : ℕ} (h : p % 2 = 1) : (p + 1) % 2 = 0 := by
  rw [Nat.add_mod, h]

private lemma odd_three_mul_add_one_mod {p : ℕ} (h : p % 2 = 1) : (3 * p + 1) % 2 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, h]

private lemma odd_two_mul_pred_div {p : ℕ} (h : p % 2 = 1) : 2 * ((p - 1) / 2) = p - 1 :=
  Nat.mul_div_cancel' ⟨p / 2, by
    have e := Nat.div_add_mod p 2; rw [h] at e; exact (Nat.eq_sub_of_add_eq e).symm⟩

private lemma prime_odd_of_ge {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : p % 2 = 1 :=
  hp.eq_two_or_odd.resolve_left (fun e => absurd (e ▸ h) nofun)

private lemma mod_eq_sub_of_lt {a m : ℕ} (h1 : m ≤ a) (h2 : a < 2 * m) : a % m = a - m := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add h1
    (by rwa [Nat.two_mul] at h2))]

private lemma q_r_eq {q k₁ r₁ k₂ r₂ : ℕ} (h1 : r₁ < q) (h2 : r₂ < q)
    (heq : k₁ * q + r₁ = k₂ * q + r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h1
  have er : r₁ = r₂ := by
    have := congrArg (· % q) heq
    simpa only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
  subst er
  exact ⟨Nat.mul_right_cancel hq (Nat.add_right_cancel heq), rfl⟩

private lemma ne_of_mod_ne_zero {n v m : ℕ} (h : n % m ≠ 0) (hv : v % m = 0) : n ≠ v :=
  fun e => h (e ▸ hv)

private lemma mod_eq_of_eq_add_mul {a r k p : ℕ} (h : a = r + k * p) (hr : r < p) :
    a % p = r := by
  rw [h, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr]

/-! ### Section 1: Basic intervals, defect sets, symmetry, and explicit example -/

/-- Closed natural-number interval `{x : ℕ | a ≤ x ∧ x ≤ b}` constructed from `Finset.range`. -/
private def iccNat (a b : ℕ) : Finset ℕ :=
  (Finset.range (b + 1)).filter (fun x => a ≤ x)

private lemma mem_iccNat {a b x : ℕ} : x ∈ iccNat a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [iccNat, Finset.mem_filter, Finset.mem_range]
  omega

private lemma card_iccNat (a b : ℕ) : (iccNat a b).card = b + 1 - a := by
  by_cases hab : a ≤ b + 1
  · have hbij : iccNat a b = (Finset.range (b + 1 - a)).image (fun k => a + k) := by
      ext x
      simp only [mem_iccNat, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨x - a, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hbij, Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]
  · have hemp : iccNat a b = ∅ := by
      ext x
      simp only [mem_iccNat, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty]
    omega

private lemma finset_sum_eq_of_le {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  by_contra hne
  have hlt : ∑ y ∈ s, f y < ∑ y ∈ s, g y :=
    Finset.sum_lt_sum hle ⟨x, hx, Nat.lt_of_le_of_ne (hle x hx) hne⟩
  omega

/-- Predicate that `z : ℤ` lies in the difference set `A - A`. -/
private def inDiff (A : Finset ℕ) (z : ℤ) : Prop :=
  ∃ b ∈ A, ∃ c ∈ A, z = (b : ℤ) - (c : ℤ)

private lemma inDiff_zero {A : Finset ℕ} (hne : A.Nonempty) : inDiff A 0 := by
  rcases hne with ⟨a, ha⟩
  exact ⟨a, ha, a, ha, by omega⟩

private lemma inDiff_neg {A : Finset ℕ} {z : ℤ} (h : inDiff A z) : inDiff A (-z) := by
  rcases h with ⟨b, hb, c, hc, rfl⟩
  exact ⟨c, hc, b, hb, by omega⟩

private lemma inDiff_of_mem {A : Finset ℕ} {b c : ℕ} (hb : b ∈ A) (hc : c ∈ A) :
    inDiff A ((b : ℤ) - (c : ℤ)) :=
  ⟨b, hb, c, hc, rfl⟩

private lemma inDiff_nat_abs {A : Finset ℕ} {z : ℤ} :
    inDiff A z ↔ inDiff A (z.natAbs : ℤ) := by
  by_cases hz : 0 ≤ z
  · have heq : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    rw [heq]
  · have heq : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [heq]
    exact ⟨inDiff_neg, fun h => by simpa only [neg_neg] using inDiff_neg h⟩

private lemma not_inDiff_of_gt {A : Finset ℕ} {M : ℕ} (hM : ∀ a ∈ A, a ≤ M) {z : ℤ}
    (hz : (M : ℤ) < z ∨ z < -(M : ℤ)) : ¬ inDiff A z := by
  rintro ⟨b, hb, c, hc, rfl⟩
  have hbM := hM b hb
  have hcM := hM c hc
  omega

/-- Positive-integer difference predicate `d ∈ A - A` for `d : ℕ`. -/
private def hasNatDiff (A : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a ∈ A, a + d ∈ A

private instance instDecidableHasNatDiff (A : Finset ℕ) (d : ℕ) : Decidable (hasNatDiff A d) :=
  decidable_of_iff (∃ a ∈ A, a + d ∈ A) Iff.rfl

private lemma inDiff_ofNat_iff {A : Finset ℕ} {d : ℕ} :
    inDiff A (d : ℤ) ↔ hasNatDiff A d := by
  constructor
  · rintro ⟨b, hb, c, hc, h⟩
    have hbc : b = c + d := by omega
    subst hbc
    exact ⟨c, hc, hb⟩
  · rintro ⟨a, ha, had⟩
    exact ⟨a + d, had, a, ha, by omega⟩

/-- Singleton-defect characterization of unique overlap at `x : ℤ` when `|A| ≥ 2`. -/
private lemma existsUnique_overlap_iff {A : Finset ℕ} (hcard : 2 ≤ A.card) (x : ℤ) :
    (∃! a₀ : ℕ, a₀ ∈ A ∧ ∀ a ∈ A, a ≠ a₀ → inDiff A (x - (a : ℤ))) ↔
      ∃ a₀ ∈ A, ¬ inDiff A (x - (a₀ : ℤ)) ∧ ∀ a ∈ A, a ≠ a₀ → inDiff A (x - (a : ℤ)) := by
  constructor
  · rintro ⟨a₀, ⟨ha₀, hall⟩, huniq⟩
    refine ⟨a₀, ha₀, ?_, hall⟩
    intro h0
    have hex : ∃ a₁ ∈ A, a₁ ≠ a₀ := by
      by_contra hno
      have hsub : A ⊆ {a₀} := by
        intro a ha
        rw [Finset.mem_singleton]
        by_contra hne
        exact hno ⟨a, ha, hne⟩
      have hle : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    rcases hex with ⟨a₁, ha₁, hne⟩
    have h1 : a₁ = a₀ := huniq a₁ ⟨ha₁, fun a ha _ => by
      by_cases haa₀ : a = a₀
      · subst haa₀; exact h0
      · exact hall a ha haa₀⟩
    exact hne h1
  · rintro ⟨a₀, ha₀, hnot, hall⟩
    refine ⟨a₀, ⟨ha₀, hall⟩, fun a₁ ⟨ha₁, hall₁⟩ => ?_⟩
    by_contra hne
    exact hnot (hall₁ a₀ ha₀ (Ne.symm hne))

private lemma hasUniqueOverlapPoint_of_nat {A : Finset ℕ} (h : HasUniqueNatOverlapPoint A) :
    HasUniqueOverlapPoint A := by
  rcases h with ⟨x, hx⟩
  exact ⟨(x : ℤ), hx⟩

private lemma hasUniqueNatOverlapPoint_of_witness {A : Finset ℕ} (x a₀ : ℕ)
    (ha₀ : a₀ ∈ A) (hnot : ¬ inDiff A ((x : ℤ) - (a₀ : ℤ)))
    (hall : ∀ a ∈ A, a ≠ a₀ → inDiff A ((x : ℤ) - (a : ℤ))) :
    HasUniqueNatOverlapPoint A := by
  refine ⟨x, a₀, ⟨ha₀, hall⟩, fun a₁ ⟨ha₁, hall₁⟩ => ?_⟩
  by_contra hne
  exact hnot (hall₁ a₀ ha₀ (Ne.symm hne))

private lemma not_hasUniqueOverlapPoint_of_no_singleton {A : Finset ℕ} (hcard : 2 ≤ A.card)
    (h : ∀ x : ℤ, (∀ a ∈ A, inDiff A (x - (a : ℤ))) ∨
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ inDiff A (x - (a₁ : ℤ)) ∧ ¬ inDiff A (x - (a₂ : ℤ))) :
    ¬ HasUniqueOverlapPoint A := by
  rintro ⟨x, hx⟩
  rcases (existsUnique_overlap_iff hcard x).1 hx with ⟨a₀, ha₀, hnot, hall⟩
  rcases h x with hall' | ⟨a₁, ha₁, a₂, ha₂, h12, hn1, hn2⟩
  · exact hnot (hall' a₀ ha₀)
  · by_cases h1 : a₁ = a₀
    · exact hn2 (hall a₂ ha₂ (by omega))
    · exact hn1 (hall a₁ ha₁ h1)

/-- For every finite set `A ⊆ ℕ` of size at least `2`, the unique-overlap property is equivalent
to the existence of an integer covered by a unique translate of `A` disjoint from `A`. -/
theorem hasUniqueOverlapPoint_iff_disjointTranslateCover {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    HasUniqueOverlapPoint A ↔ HasUniqueDisjointTranslateCover A := by
  have hdisj : ∀ x : ℤ, ∀ a₀ : ℕ,
      (∀ a ∈ A, ∀ b ∈ A, x - (a₀ : ℤ) + (a : ℤ) ≠ (b : ℤ)) ↔ ¬ inDiff A (x - (a₀ : ℤ)) := by
    intro x a₀
    constructor
    · intro hd ⟨b, hb, a, ha, heq⟩
      exact hd a ha b hb (by omega)
    · intro hn a ha b hb heq
      exact hn ⟨b, hb, a, ha, by omega⟩
  constructor
  · rintro ⟨x, hx⟩
    rcases (existsUnique_overlap_iff hcard x).1 hx with ⟨a₀, ha₀, hnot, hall⟩
    refine ⟨x, x - (a₀ : ℤ), ⟨⟨a₀, ha₀, by omega⟩, (hdisj x a₀).2 hnot⟩, ?_⟩
    rintro t ⟨⟨a₁, ha₁, hta₁⟩, htd⟩
    have ht : t = x - (a₁ : ℤ) := by omega
    subst ht
    have hn1 : ¬ inDiff A (x - (a₁ : ℤ)) := (hdisj x a₁).1 htd
    have heq : a₁ = a₀ := by
      by_contra hne
      exact hn1 (hall a₁ ha₁ hne)
    omega
  · rintro ⟨x, t, ⟨⟨a₀, ha₀, hta₀⟩, htd⟩, huniq⟩
    have ht : t = x - (a₀ : ℤ) := by omega
    refine ⟨x, (existsUnique_overlap_iff hcard x).2 ⟨a₀, ha₀, ?_, ?_⟩⟩
    · apply (hdisj x a₀).1
      simpa only [← ht] using htd
    · intro a ha hne
      by_contra hna
      have heqt : x - (a : ℤ) = t :=
        huniq (x - (a : ℤ)) ⟨⟨a, ha, by omega⟩, (hdisj x a).2 hna⟩
      omega

/-- Symmetry of the closed-form threshold: `maxOverlapInterval p q = maxOverlapInterval q p`. -/
theorem maxOverlapInterval_comm (p q : ℕ) :
    maxOverlapInterval p q = maxOverlapInterval q p := by
  simp only [maxOverlapInterval, min_comm p q, max_comm p q]

private lemma isUniformPrimeSet_comm {p q N : ℕ} {A : Finset ℕ} :
    IsUniformPrimeSet p q N A ↔ IsUniformPrimeSet q p N A := by
  simp only [IsUniformPrimeSet, mul_comm p q]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩⟩

private lemma isUniformPrimeSet_mono {p q N₁ N₂ : ℕ} {A : Finset ℕ}
    (h : N₁ ≤ N₂) (hA : IsUniformPrimeSet p q N₁ A) : IsUniformPrimeSet p q N₂ A :=
  ⟨fun a ha => (hA.1 a ha).trans h, hA.2⟩

/-- Verification of the explicit example from MathOverflow 449542: for `p = 2`, `q = 3`,
`A = {0, 4, 5, 9, 11, 16}` is admissible on `[0, 16]` and `x = 7` satisfies `x - a ∈ A - A` for
every `a ∈ A \ {a₀}` with the unique element `a₀ = 4`. -/
theorem itay_example_unique_overlap :
    let A : Finset ℕ := {0, 4, 5, 9, 11, 16}
    IsUniformPrimeSet 2 3 16 A ∧
      ∃! a₀ : ℕ, a₀ ∈ A ∧
        ∀ a ∈ A, a ≠ a₀ → ∃ b ∈ A, ∃ c ∈ A, (7 : ℤ) - (a : ℤ) = (b : ℤ) - (c : ℤ) := by
  dsimp only
  have hcard : ({0, 4, 5, 9, 11, 16} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  refine ⟨⟨?_, by simp, hcard, ?_, ?_⟩, 4, ⟨by simp, ?_⟩, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · intro r hr
    have hcases : r = 0 ∨ r = 1 := by omega
    rcases hcases with rfl | rfl
    · have hf : ({0, 4, 5, 9, 11, 16} : Finset ℕ).filter (fun a => a % 2 = 0) = {0, 4, 16} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hf]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    · have hf : ({0, 4, 5, 9, 11, 16} : Finset ℕ).filter (fun a => a % 2 = 1) = {5, 9, 11} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hf]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  · intro r hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hf : ({0, 4, 5, 9, 11, 16} : Finset ℕ).filter (fun a => a % 3 = 0) = {0, 9} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hf, Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · have hf : ({0, 4, 5, 9, 11, 16} : Finset ℕ).filter (fun a => a % 3 = 1) = {4, 16} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hf, Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · have hf : ({0, 4, 5, 9, 11, 16} : Finset ℕ).filter (fun a => a % 3 = 2) = {5, 11} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hf, Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  · intro a ha hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by simp, 4, by simp, by omega⟩
    · exact absurd rfl hne
    · exact ⟨11, by simp, 9, by simp, by omega⟩
    · exact ⟨9, by simp, 11, by simp, by omega⟩
    · exact ⟨0, by simp, 4, by simp, by omega⟩
    · exact ⟨0, by simp, 9, by simp, by omega⟩
  · rintro a₁ ⟨ha₁, hall₁⟩
    by_contra hne
    rcases hall₁ 4 (by simp) (Ne.symm hne) with ⟨b, hb, c, hc, hbc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
    omega

/-! ### Section 2: Difference-free independence bound and even-prime regime `N(2, q) = 3q - 1` -/

/-- Helper proving `x = y` when `x < 2 * d`, `y < 2 * d`, `x % d = y % d`, and `y ≠ x + d`,
`x ≠ y + d`. -/
private lemma eq_of_mod_eq_lt_two_mul {d x y : ℕ} (hx : x < 2 * d) (hy : y < 2 * d)
    (hmod : x % d = y % d) (h1 : y ≠ x + d) (h2 : x ≠ y + d) : x = y := by
  have hx1 := Nat.div_add_mod x d
  have hy1 := Nat.div_add_mod y d
  have hqx : x / d = 0 ∨ x / d = 1 := by
    by_cases hlt : x < d
    · exact Or.inl (Nat.div_eq_of_lt hlt)
    · right
      apply Nat.div_eq_of_lt_le (by omega)
      rw [show (1 + 1) * d = 2 * d from rfl]; exact hx
  have hqy : y / d = 0 ∨ y / d = 1 := by
    by_cases hlt : y < d
    · exact Or.inl (Nat.div_eq_of_lt hlt)
    · right
      apply Nat.div_eq_of_lt_le (by omega)
      rw [show (1 + 1) * d = 2 * d from rfl]; exact hy
  rcases hqx with cx | cx <;> rcases hqy with cy | cy <;>
    (rw [cx] at hx1; rw [cy] at hy1; simp only [mul_zero, mul_one, zero_add] at hx1 hy1; omega)

/-- If `A` avoids positive difference `d ≥ 1` and lies in `{0, ..., L - 1}`, then writing
`L = 2 * m * d + t` (`t < 2d`) gives `|A| ≤ m * d + min t d = min (L - m * d) ((m + 1) * d)`. -/
private lemma card_le_of_not_hasNatDiff {A : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hfree : ¬ hasNatDiff A d) :
    ∀ L : ℕ, (∀ a ∈ A, a < L) →
      let m := L / (2 * d)
      A.card ≤ min (L - m * d) ((m + 1) * d) := by
  have hgen : ∀ L : ℕ, ∀ B : Finset ℕ, ¬ hasNatDiff B d → (∀ a ∈ B, a < L) →
      B.card ≤ min (L - (L / (2 * d)) * d) ((L / (2 * d) + 1) * d) := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro A hfree hA
      by_cases hlt : L < 2 * d
      · have hm : L / (2 * d) = 0 := Nat.div_eq_of_lt hlt
        simp only [hm, zero_mul, Nat.sub_zero, zero_add, one_mul, le_min_iff]
        refine ⟨?_, ?_⟩
        · have hsub : A ⊆ Finset.range L := fun a ha => Finset.mem_range.2 (hA a ha)
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
        · have hinj : Set.InjOn (fun a => a % d) (A : Set ℕ) := fun x hx y hy hxy =>
            eq_of_mod_eq_lt_two_mul ((hA x hx).trans hlt) ((hA y hy).trans hlt) hxy
              (fun h => hfree ⟨x, hx, h ▸ hy⟩) (fun h => hfree ⟨y, hy, h ▸ hx⟩)
          have hsub : A.image (fun a => a % d) ⊆ Finset.range d := by
            intro r hr
            rcases Finset.mem_image.1 hr with ⟨a, _, rfl⟩
            exact Finset.mem_range.2 (Nat.mod_lt a hd)
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      · have hge : 2 * d ≤ L := by omega
        set L' := L - 2 * d with hs_0
        let A₁ := A.filter (fun a => a < L')
        let A₂ := A.filter (fun a => L' ≤ a)
        have hsplit : A.card = A₁.card + A₂.card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega))]
          congr 1
          ext a
          simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun ha => if h : a < L' then Or.inl ⟨ha, h⟩ else Or.inr ⟨ha, by omega⟩,
            fun h => h.elim And.left And.left⟩
        have h1 : A₁.card ≤ min (L' - (L' / (2 * d)) * d) ((L' / (2 * d) + 1) * d) :=
          ih L' (by omega) A₁
            (fun ⟨a, ha, had⟩ => hfree ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 had).1⟩)
            (fun a ha => (Finset.mem_filter.1 ha).2)
        have h2 : A₂.card ≤ d := by
          have hinj : Set.InjOn (fun a => (a - L') % d) (A₂ : Set ℕ) := by
            intro x hx y hy hxy
            have hx' := Finset.mem_filter.1 hx
            have hy' := Finset.mem_filter.1 hy
            have hsub_eq := eq_of_mod_eq_lt_two_mul
              (show x - L' < 2 * d by have := hA x hx'.1; omega)
              (show y - L' < 2 * d by have := hA y hy'.1; omega) hxy
              (fun h => hfree ⟨x, hx'.1, by rw [show x + d = y by omega]; exact hy'.1⟩)
              (fun h => hfree ⟨y, hy'.1, by rw [show y + d = x by omega]; exact hx'.1⟩)
            omega
          have hsub : A₂.image (fun a => (a - L') % d) ⊆ Finset.range d := by
            intro r hr
            rcases Finset.mem_image.1 hr with ⟨a, _, rfl⟩
            exact Finset.mem_range.2 (Nat.mod_lt _ hd)
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
        have hdiv : L / (2 * d) = L' / (2 * d) + 1 := by
          have heq : L = L' + 2 * d := by omega
          rw [heq, Nat.add_div_right L' (by omega)]
        have hmin1 : A₁.card ≤ L' - L' / (2 * d) * d := (le_min_iff.1 h1).1
        have hmin2 : A₁.card ≤ (L' / (2 * d) + 1) * d := (le_min_iff.1 h1).2
        have hmd_le : L' / (2 * d) * d ≤ L' := by
          have hdm := Nat.div_mul_le_self L' (2 * d)
          exact (Nat.mul_le_mul_left (L' / (2 * d))
            (Nat.le_mul_of_pos_left d Nat.two_pos)).trans hdm
        rw [hdiv, hsplit, Nat.add_mul (L' / (2 * d)) 1 d, one_mul, le_min_iff]
        refine ⟨?_, ?_⟩
        · have hs := Nat.add_le_add hmin1 h2
          refine hs.trans (le_of_eq ?_)
          generalize L' / (2 * d) * d = md at hmd_le ⊢
          omega
        · rw [Nat.add_mul (L' / (2 * d) + 1) 1 d, one_mul]
          exact Nat.add_le_add hmin2 h2
  exact fun L hA => hgen L A hfree hA

/-- Specialized independence inequality avoiding case analysis on `L / (2 * d)`: for every `m : ℕ`
with `2 * m * d ≤ L < 2 * (m + 1) * d`, `|A| ≤ L - m * d` and `|A| ≤ (m + 1) * d`. -/
private lemma card_le_of_not_hasNatDiff_band {A : Finset ℕ} {d L m : ℕ} (hd : 0 < d)
    (hfree : ¬ hasNatDiff A d) (hA : ∀ a ∈ A, a < L)
    (hlo : 2 * m * d ≤ L) (hhi : L < 2 * (m + 1) * d) :
    A.card ≤ L - m * d ∧ A.card ≤ (m + 1) * d := by
  have hm : L / (2 * d) = m := by
    apply Nat.div_eq_of_lt_le
    · rwa [show m * (2 * d) = 2 * m * d by
        rw [← Nat.mul_assoc, Nat.mul_comm m 2]]
    · rwa [show (m + 1) * (2 * d) = 2 * (m + 1) * d by
        rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) 2]]
  have h := card_le_of_not_hasNatDiff hd hfree L hA
  dsimp only at h
  rw [hm] at h
  exact le_min_iff.1 h

/-- Existence of the smallest missing positive difference `d₁ ∈ [1, M + 1]` for a set `A ⊆ [0, M]`,
and `2 * d₁ ≤ M` whenever `0 ∈ A` and `¬ HasUniqueNatOverlapPoint A`. -/
private lemma least_missing_natDiff {A : Finset ℕ} {M : ℕ} (hM : ∀ a ∈ A, a ≤ M) (h0 : 0 ∈ A)
    (hno : ¬ HasUniqueNatOverlapPoint A) :
    ∃ d₁ : ℕ, 1 ≤ d₁ ∧ 2 * d₁ ≤ M ∧ ¬ hasNatDiff A d₁ ∧
      ∀ d : ℕ, 1 ≤ d → d < d₁ → hasNatDiff A d := by
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ¬ hasNatDiff A d := by
    refine ⟨M + 1, by omega, ?_⟩
    rintro ⟨a, _, had⟩
    have := hM (a + (M + 1)) had
    omega
  let d₁ := @Nat.find _ (Classical.decPred _) hex
  have hd₁ : 1 ≤ d₁ ∧ ¬ hasNatDiff A d₁ := @Nat.find_spec _ (Classical.decPred _) hex
  have hmin : ∀ d : ℕ, 1 ≤ d → d < d₁ → hasNatDiff A d := by
    intro d hd hlt
    by_contra hnf
    exact @Nat.find_min _ (Classical.decPred _) hex _ hlt ⟨hd, hnf⟩
  refine ⟨d₁, hd₁.1, ?_, hd₁.2, hmin⟩
  by_contra h2
  apply hno
  refine hasUniqueNatOverlapPoint_of_witness d₁ 0 h0 ?_ ?_
  · rw [show ((d₁ : ℤ) - ((0 : ℕ) : ℤ)) = (d₁ : ℤ) by omega, inDiff_ofNat_iff]
    exact hd₁.2
  · intro a ha hne
    have haM := hM a ha
    have hapos : 1 ≤ a := by omega
    rw [inDiff_nat_abs]
    set u := ((d₁ : ℤ) - (a : ℤ)).natAbs with hs_1
    by_cases hu0 : u = 0
    · rw [hu0]; exact inDiff_zero ⟨0, h0⟩
    · have hult : u < d₁ := by omega
      exact inDiff_ofNat_iff.2 (hmin u (by omega) hult)

/-- For a 3-element chain `{r, r + d, r + 2d}`, any `d`-free set `A` has at most 2 elements in the
chain, and equality implies `r ∈ A ∧ r + d ∉ A ∧ r + 2d ∈ A`. -/
private lemma three_chain_le_two {A : Finset ℕ} {d : ℕ} (hd : 0 < d) (hfree : ¬ hasNatDiff A d)
    (r : ℕ) :
    (A ∩ ({r, r + d, r + 2 * d} : Finset ℕ)).card ≤ 2 ∧
      ((A ∩ ({r, r + d, r + 2 * d} : Finset ℕ)).card = 2 →
        r ∈ A ∧ r + d ∉ A ∧ r + 2 * d ∈ A) := by
  by_cases hmid : r + d ∈ A
  · have hr : r ∉ A := fun h => hfree ⟨r, h, hmid⟩
    have hr2 : r + 2 * d ∉ A := fun h => hfree ⟨r + d, hmid, by
      have : r + d + d = r + 2 * d := by omega
      rwa [this]⟩
    have heq : A ∩ ({r, r + d, r + 2 * d} : Finset ℕ) = {r + d} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl⟩
        · exact absurd hx hr
        · rfl
        · exact absurd hx hr2
      · rintro rfl
        exact ⟨hmid, Or.inr (Or.inl rfl)⟩
    rw [heq, Finset.card_singleton]
    exact ⟨by omega, fun h => by omega⟩
  · have hsub : A ∩ ({r, r + d, r + 2 * d} : Finset ℕ) ⊆ ({r, r + 2 * d} : Finset ℕ) := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx.1 hmid
      · exact Or.inr rfl
    have hc2 : ({r, r + 2 * d} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    refine ⟨(Finset.card_le_card hsub).trans (by omega), fun h2 => ?_⟩
    have heq : A ∩ ({r, r + d, r + 2 * d} : Finset ℕ) = ({r, r + 2 * d} : Finset ℕ) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hr : r ∈ A := (Finset.mem_inter.1 (heq ▸ Finset.mem_insert_self r _)).1
    have hr2 : r + 2 * d ∈ A :=
      (Finset.mem_inter.1 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    exact ⟨hr, hmid, hr2⟩

/-- Number of even natural numbers in `{0, ..., q - 1}` for an odd `q` is `(q + 1) / 2`. -/
private lemma card_even_range_odd {q : ℕ} (hq : q % 2 = 1) :
    ((Finset.range q).filter (fun x => x % 2 = 0)).card = (q + 1) / 2 := by
  have heq : (Finset.range q).filter (fun x => x % 2 = 0) =
      (Finset.range ((q + 1) / 2)).image (fun k => 2 * k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxq, hx2⟩
      exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by nofun)), Finset.card_range]

/-- Lower bound for `p = 2` and any odd `q ≥ 3`: every admissible `A ⊆ [0, 3q - 1]` has a
natural-number unique-overlap witness. -/
private lemma even_prime_lower {q : ℕ} (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) {A : Finset ℕ}
    (hA : IsUniformPrimeSet 2 q (3 * q - 1) A) : HasUniqueNatOverlapPoint A := by
  by_contra hno
  rcases hA with ⟨hbound, h0, hcard, hmod2, _⟩
  rcases least_missing_natDiff hbound h0 hno with ⟨d₁, hd1, h2d1, hfree, _⟩
  have hlt : ∀ a ∈ A, a < 3 * q := fun a ha => by have := hbound a ha; omega
  have hd1_eq : d₁ = q := by
    set m := (3 * q) / (2 * d₁) with hs_2
    have hdm : m * (2 * d₁) ≤ 3 * q ∧ 3 * q < (m + 1) * (2 * d₁) := by
      have h1 := Nat.div_mul_le_self (3 * q) (2 * d₁)
      have h2 := Nat.lt_div_mul_add (a := 3 * q) (b := 2 * d₁) (by omega)
      exact ⟨h1, by simpa only [Nat.add_mul, one_mul] using h2⟩
    have hbd := card_le_of_not_hasNatDiff hd1 hfree (3 * q) hlt
    dsimp only at hbd
    have hb1 : 2 * q ≤ 3 * q - m * d₁ := by rw [← hcard]; exact (le_min_iff.1 hbd).1
    have hb2 : 2 * q ≤ (m + 1) * d₁ := by rw [← hcard]; exact (le_min_iff.1 hbd).2
    have hm1 : m = 1 := by
      by_cases hm0 : m = 0
      · rw [hm0] at hdm; omega
      · by_cases hm2 : 2 ≤ m
        · have hmd : m * d₁ ≤ q := by omega
          have h2md : 2 * (m * d₁) ≤ 2 * q := by omega
          have hadd : (m + 1) * (2 * d₁) = 2 * (m * d₁) + 2 * d₁ := by
            rw [Nat.add_mul, one_mul, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
          have h2d_le : 2 * d₁ ≤ m * d₁ := Nat.mul_le_mul_right d₁ hm2
          have hdm1 : m * (2 * d₁) = 2 * (m * d₁) := by
            rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
          omega
        · exact Nat.le_antisymm (by omega) (Nat.pos_of_ne_zero hm0)
    rw [hm1, one_mul] at hb1; rw [hm1] at hb2
    omega
  subst d₁
  have hpart : A = (Finset.range q).biUnion
      (fun r => A ∩ ({r, r + q, r + 2 * q} : Finset ℕ)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hx3 := hlt x hx
      refine ⟨x % q, Nat.mod_lt x (by omega), hx, ?_⟩
      have hdiv : x / q = 0 ∨ x / q = 1 ∨ x / q = 2 := by
        by_contra hbad
        have h1 := Nat.mul_le_mul_left q
          (show 3 ≤ x / q by generalize x / q = qx at hbad ⊢; omega)
        have h2 := Nat.div_mul_le_self x q
        rw [Nat.mul_comm] at h2; omega
      have hdm := Nat.div_add_mod x q
      rcases hdiv with h | h | h <;> (rw [h] at hdm; omega)
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ)
      (fun r => A ∩ ({r, r + q, r + 2 * q} : Finset ℕ)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    refine Finset.disjoint_left.2 (fun x hx₁ hx₂ => ?_)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    omega
  have hsum : (∑ r ∈ Finset.range q, (A ∩ ({r, r + q, r + 2 * q} : Finset ℕ)).card) = 2 * q := by
    rw [← Finset.card_biUnion hdisj, ← hpart, hcard]
  have hle : ∀ r ∈ Finset.range q, (A ∩ ({r, r + q, r + 2 * q} : Finset ℕ)).card ≤ 2 :=
    fun r _ => (three_chain_le_two (by omega) hfree r).1
  have hall2 : ∀ r ∈ Finset.range q, (A ∩ ({r, r + q, r + 2 * q} : Finset ℕ)).card = 2 := by
    have hsum2 : (∑ _r ∈ Finset.range q, (2 : ℕ)) = 2 * q := by
      rw [Finset.sum_const, Finset.card_range]; exact Nat.mul_comm q 2
    exact finset_sum_eq_of_le hle (hsum.trans hsum2.symm)
  have hmem : ∀ r < q, r ∈ A ∧ r + 2 * q ∈ A := by
    intro r hr
    have h := (three_chain_le_two (by omega) hfree r).2 (hall2 r (Finset.mem_range.2 hr))
    exact ⟨h.1, h.2.2⟩
  let E₁ := (Finset.range q).filter (fun x => x % 2 = 0)
  let E₂ := E₁.image (fun x => x + 2 * q)
  have hsub : E₁ ∪ E₂ ⊆ A.filter (fun a => a % 2 = 0) := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases Finset.mem_filter.1 hx1 with ⟨hxq, hxe⟩
      exact Finset.mem_filter.2 ⟨(hmem x (Finset.mem_range.1 hxq)).1, hxe⟩
    · rcases Finset.mem_image.1 hx2 with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.1 hr with ⟨hrq, hre⟩
      exact Finset.mem_filter.2 ⟨(hmem r (Finset.mem_range.1 hrq)).2, by omega⟩
  have hdisjE : Disjoint E₁ E₂ := by
    refine Finset.disjoint_left.2 (fun x hx1 hx2 => ?_)
    rcases Finset.mem_image.1 hx2 with ⟨r, _, rfl⟩
    have hxq := Finset.mem_range.1 (Finset.mem_filter.1 hx1).1
    omega
  have hcE1 : E₁.card = (q + 1) / 2 := card_even_range_odd hqodd
  have hcE2 : E₂.card = (q + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (add_left_injective _), hcE1]
  have hle_even : E₁.card + E₂.card ≤ q := by
    rw [← Finset.card_union_of_disjoint hdisjE]
    exact (Finset.card_le_card hsub).trans (by rw [hmod2 0 (by omega)])
  omega

/-- Upper bound for `p = 2` and any odd `q ≥ 3`: `A = [0, q - 1] ∪ [2q + 1, 3q]` is admissible on
`[0, 3q]` and fails `HasUniqueOverlapPoint`. -/
private lemma even_prime_upper {q : ℕ} (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) :
    ∃ A : Finset ℕ, IsUniformPrimeSet 2 q (3 * q) A ∧ ¬ HasUniqueOverlapPoint A := by
  let L := iccNat 0 (q - 1)
  let R := iccNat (2 * q + 1) (3 * q)
  let A := L ∪ R
  have hdisj : Disjoint L R := Finset.disjoint_left.2 (fun x hx1 hx2 => by
    rw [mem_iccNat] at hx1 hx2; omega)
  have hmemA : ∀ x : ℕ, x ∈ A ↔ x ≤ q - 1 ∨ (2 * q + 1 ≤ x ∧ x ≤ 3 * q) := by
    intro x
    simp only [A, L, R, Finset.mem_union, mem_iccNat]
    omega
  have hcard : A.card = 2 * q := by
    rw [Finset.card_union_of_disjoint hdisj, card_iccNat, card_iccNat]
    omega
  have hadm : IsUniformPrimeSet 2 q (3 * q) A := by
    refine ⟨fun a ha => by rw [hmemA] at ha; omega, (hmemA 0).2 (Or.inl (Nat.zero_le _)),
      hcard, ?_, ?_⟩
    · intro r hr
      have hsplit : (A.filter (fun a => a % 2 = r)).card =
          (L.filter (fun a => a % 2 = r)).card + (R.filter (fun a => a % 2 = r)).card := by
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hbijR : (R.filter (fun a => a % 2 = r)).card =
          (L.filter (fun a => a % 2 = 1 - r)).card := by
        have himg : R.filter (fun a => a % 2 = r) =
            (L.filter (fun a => a % 2 = 1 - r)).image (fun a => a + (2 * q + 1)) := by
          ext x
          simp only [L, R, Finset.mem_filter, mem_iccNat, Finset.mem_image]
          constructor
          · intro hx
            exact ⟨x - (2 * q + 1), (by omega), by omega⟩
          · rintro ⟨a, ha, rfl⟩
            omega
        rw [himg, Finset.card_image_of_injective _ (add_left_injective _)]
      have hsumL : (L.filter (fun a => a % 2 = r)).card +
          (L.filter (fun a => a % 2 = 1 - r)).card = L.card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega))]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hx => by
          by_cases hxr : x % 2 = r
          · exact Or.inl ⟨hx, hxr⟩
          · exact Or.inr ⟨hx, by omega⟩⟩
      rw [hsplit, hbijR, hsumL, card_iccNat]
      omega
    · intro r hr
      have heq : A.filter (fun a => a % q = r) =
          if r = 0 then {0, 3 * q} else {r, 2 * q + r} := by
        split_ifs with hr0
        · subst hr0
          ext x
          simp only [Finset.mem_filter, hmemA, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hxm⟩
            have hq_dvd := Nat.div_add_mod x q
            have hdiv : x / q ≤ 3 := by
              by_contra hgt
              have := Nat.mul_le_mul_left q (Nat.lt_of_not_ge hgt)
              omega
            generalize x / q = qx at hdiv hq_dvd
            have hc : qx = 0 ∨ qx = 1 ∨ qx = 2 ∨ qx = 3 := by omega
            rcases hc with h | h | h | h <;> (rw [h] at hq_dvd; omega)
          · rintro (rfl | rfl)
            · exact ⟨by omega, by simp⟩
            · exact ⟨by omega, Nat.mul_mod_left 3 q⟩
        · ext x
          simp only [Finset.mem_filter, hmemA, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, hxm⟩
            have hq_dvd := Nat.div_add_mod x q
            have hdiv : x / q ≤ 3 := by
              by_contra hgt
              have := Nat.mul_le_mul_left q (Nat.lt_of_not_ge hgt)
              omega
            generalize x / q = qx at hdiv hq_dvd
            have hc : qx = 0 ∨ qx = 1 ∨ qx = 2 ∨ qx = 3 := by omega
            rcases hc with h | h | h | h <;> (rw [h] at hq_dvd; omega)
          · rintro (rfl | rfl)
            · exact ⟨by omega, Nat.mod_eq_of_lt hr⟩
            · refine ⟨by omega, ?_⟩
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      rw [heq]
      split_ifs with hr0
      · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hdiff : ∀ z : ℤ, inDiff A z ↔
      z.natAbs ≤ q - 1 ∨ (q + 2 ≤ z.natAbs ∧ z.natAbs ≤ 3 * q) := by
    intro z
    rw [inDiff_nat_abs]
    set u := z.natAbs with hs_3
    constructor
    · rintro ⟨b, hb, c, hc, hbc⟩
      rw [hmemA] at hb hc; clear_value u; clear * - hb hc hbc hq3; omega
    · rintro (hu | ⟨hu1, hu2⟩)
      · exact ⟨u, (hmemA u).2 (by omega), 0, (hmemA 0).2 (Or.inl (Nat.zero_le _)), by omega⟩
      · by_cases hu3 : u ≤ 2 * q + 1
        · exact ⟨2 * q + 1, (hmemA _).2 (by omega), 2 * q + 1 - u,
            (hmemA _).2 (by omega), by omega⟩
        · exact ⟨u, (hmemA u).2 (by omega), 0, (hmemA 0).2 (Or.inl (Nat.zero_le _)), by omega⟩
  refine ⟨A, hadm, not_hasUniqueOverlapPoint_of_no_singleton (by omega) (fun x => ?_)⟩
  have hnotD : ∀ a : ℕ, ¬ (x - (a : ℤ)).natAbs ≤ q - 1 →
      ¬ (q + 2 ≤ (x - (a : ℤ)).natAbs ∧ (x - (a : ℤ)).natAbs ≤ 3 * q) →
      ¬ inDiff A (x - (a : ℤ)) := by
    intro a h1 h2 hD
    rcases (hdiff _).1 hD with h | h
    · exact h1 h
    · exact h2 h
  have hn' : ∀ a : ℕ, (x - (a : ℤ)).natAbs = q ∨ (x - (a : ℤ)).natAbs = q + 1 ∨
      3 * q < (x - (a : ℤ)).natAbs → ¬ inDiff A (x - (a : ℤ)) := fun a h =>
    hnotD a (by omega) (by omega)
  have hp2 : ∀ a b : ℕ, a < b → a ∈ A → b ∈ A →
      ((x - (a : ℤ)).natAbs = q ∨ (x - (a : ℤ)).natAbs = q + 1 ∨ 3 * q < (x - (a : ℤ)).natAbs) →
      ((x - (b : ℤ)).natAbs = q ∨ (x - (b : ℤ)).natAbs = q + 1 ∨ 3 * q < (x - (b : ℤ)).natAbs) →
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ inDiff A (x - (a₁ : ℤ)) ∧ ¬ inDiff A (x - (a₂ : ℤ)) :=
    fun a b hlt ha hb h1 h2 => ⟨a, ha, b, hb, Nat.ne_of_lt hlt, hn' a h1, hn' b h2⟩
  have ha0 : 0 ∈ A := (hmemA 0).2 (Or.inl (Nat.zero_le _))
  have ha1 : 1 ∈ A := (hmemA 1).2 (Or.inl (Nat.le_sub_one_of_lt (lt_of_lt_of_le (leRfl rfl) hq3)))
  have haq : q - 1 ∈ A := (hmemA _).2 (Or.inl le_rfl)
  have ha2 : 2 * q + 1 ∈ A := (hmemA _).2 (Or.inr ⟨le_rfl, by omega⟩)
  have ha3 : 3 * q ∈ A := (hmemA _).2 (Or.inr ⟨by omega, le_rfl⟩)
  have hlt1 : q - 1 < 3 * q := by omega
  have hlt2 : 0 < 2 * q + 1 := Nat.succ_pos _
  by_cases hx1 : x ≤ -2
  · exact Or.inr (hp2 (3 * q - 1) (3 * q)
      (Nat.sub_lt (Nat.mul_pos (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hq3)) Nat.one_pos)
      ((hmemA _).2 (Or.inr (by omega))) ha3
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega))))
  · by_cases hx2 : x = -1
    · exact Or.inr (hp2 (q - 1) (3 * q) hlt1 haq ha3 (Or.inl (by omega))
        (Or.inr (Or.inr (by omega))))
    · by_cases hx3 : x ≤ (q - 1 : ℕ)
      · exact Or.inl (fun a ha =>
          (hdiff _).2 (by rw [hmemA] at ha; clear * - ha hx1 hx2 hx3 hq3; omega))
      · by_cases hx4 : x = (q : ℤ)
        · exact Or.inr (hp2 0 (2 * q + 1) hlt2 ha0 ha2 (Or.inl (by clear * - hx4; omega))
            (Or.inr (Or.inl (by clear * - hx4; omega))))
        · by_cases hx5 : x ≤ (2 * q - 1 : ℕ)
          · set u0 : ℕ := (x - (q : ℤ) - 1).toNat with hu0_def
            have hu0 : u0 + 1 ≤ q - 1 ∧ x = (u0 : ℤ) + (q : ℤ) + 1 := by
              clear * - hu0_def hx3 hx4 hx5 hq3; omega
            clear_value u0
            exact Or.inr (hp2 u0 (u0 + 1) (Nat.lt_succ_self _)
              ((hmemA _).2 (Or.inl (Nat.le_of_succ_le hu0.1))) ((hmemA _).2 (Or.inl hu0.1))
              (Or.inr (Or.inl (by clear * - hu0; omega))) (Or.inl (by clear * - hu0; omega)))
          · by_cases hx6 : x = (2 * q : ℤ)
            · exact Or.inr (hp2 (q - 1) (3 * q) hlt1 haq ha3
                (Or.inr (Or.inl (by clear * - hx6 hq3; omega)))
                (Or.inl (by clear * - hx6; omega)))
            · by_cases hx7 : x ≤ (3 * q : ℕ)
              · exact Or.inl (fun a ha =>
                  (hdiff _).2 (by rw [hmemA] at ha; clear * - ha hx5 hx6 hx7 hq3; omega))
              · by_cases hx8 : x = (3 * q + 1 : ℤ)
                · exact Or.inr (hp2 0 (2 * q + 1) hlt2 ha0 ha2
                    (Or.inr (Or.inr (by clear * - hx8; omega)))
                    (Or.inl (by clear * - hx8; omega)))
                · exact Or.inr (hp2 0 1 Nat.one_pos ha0 ha1
                    (Or.inr (Or.inr (by clear * - hx7 hx8; omega)))
                    (Or.inr (Or.inr (by clear * - hx7 hx8; omega))))

/-- Exact interval threshold for `p = 2` and every odd prime `q`: `N(2, q) = 3 * q - 1`. -/
theorem even_prime_exact {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet 2 q N A → HasUniqueOverlapPoint A}
      (3 * q - 1) := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  refine ⟨fun A hA => hasUniqueOverlapPoint_of_nat (even_prime_lower hq3 hqodd hA), ?_⟩
  intro N hN
  by_contra hgt
  rcases even_prime_upper hq3 hqodd with ⟨A, hadm, hnot⟩
  exact hnot (hN A (isUniformPrimeSet_mono (by omega) hadm))

/-! ### Section 3: Universal odd-prime lower bound `N(p, q) ≥ (3p + 1)q / 2 - 2` -/

/-- Gap-localization lemma for odd prime pairs `3 ≤ p < q`: if `A ⊆ [0, M]` has `|A| = p * q`
with `M ≤ (3p + 1)q / 2 - 1` (and `p ≥ 5` when `M = (3p + 1)q / 2 - 1`) and `1 ≤ d ≤ M` satisfies
`¬ hasNatDiff A d`, then either `(p * q + 1) / 2 ≤ d ≤ (M + 1) - p * q` or `p * q ≤ d`. -/
private lemma odd_prime_gap_split {p q M d : ℕ} (hp3 : 3 ≤ p) (hodd_p : p % 2 = 1)
    (hodd_q : q % 2 = 1) (hpq : p < q)
    (hM : M + 1 ≤ (3 * p + 1) * q / 2)
    (hMstrict : p = 3 → M + 1 ≤ (3 * p + 1) * q / 2 - 1)
    {A : Finset ℕ} (hbound : ∀ a ∈ A, a ≤ M) (hcard : A.card = p * q)
    (hd1 : 1 ≤ d) (hdM : d ≤ M) (hfree : ¬ hasNatDiff A d) :
    ((p * q + 1) / 2 ≤ d ∧ d ≤ M + 1 - p * q) ∨ p * q ≤ d := by
  have hlt : ∀ a ∈ A, a < M + 1 := fun a ha => by have := hbound a ha; omega
  set m := (M + 1) / (2 * d) with hs_4
  have hbd := card_le_of_not_hasNatDiff hd1 hfree (M + 1) hlt
  dsimp only at hbd
  have hb1 : p * q ≤ M + 1 - m * d := by rw [← hcard]; exact (le_min_iff.1 hbd).1
  have hb2 : p * q ≤ (m + 1) * d := by rw [← hcard]; exact (le_min_iff.1 hbd).2
  have h2f : 2 * ((3 * p + 1) * q / 2) = (3 * p + 1) * q := by
    have hev : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    omega
  by_cases hm0 : m = 0
  · right
    rw [hm0, zero_add, one_mul] at hb2
    exact hb2
  · by_cases hm1 : m = 1
    · left
      rw [hm1, one_mul] at hb1; rw [hm1] at hb2
      have hpq_odd : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
      exact (by omega)
    · exfalso
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm2 : 2 ≤ m := by omega
      have hmd0 : m * d ≤ M + 1 :=
        (Nat.mul_le_mul_left m (Nat.le_mul_of_pos_left d Nat.two_pos)).trans
        (Nat.div_mul_le_self (M + 1) (2 * d))
      have hmd : m * d ≤ M + 1 - p * q := by omega
      have h1 : (m + 1) * (m * d) ≤ (m + 1) * (M + 1 - p * q) :=
        Nat.mul_le_mul_left (m + 1) hmd
      have h2 : m * (p * q) ≤ m * ((m + 1) * d) := Nat.mul_le_mul_left m hb2
      have hcomm : m * ((m + 1) * d) = (m + 1) * (m * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm m (m + 1), Nat.mul_assoc]
      have h3 : 2 * (m * (p * q)) ≤ 2 * ((m + 1) * (M + 1 - p * q)) := by omega
      have hsub : 2 * (M + 1 - p * q) ≤ (p + 1) * q := by
        have : 2 * (M + 1) ≤ (3 * p + 1) * q := by omega
        have : (3 * p + 1) * q = 2 * (p * q) + (p + 1) * q := by
          rw [← Nat.mul_assoc 2 p q]
          have : 3 * p + 1 = 2 * p + (p + 1) := by omega
          rw [this, Nat.add_mul]
        omega
      by_cases hp_eq : p = 3
      · subst hp_eq
        have hMs := hMstrict rfl
        have hMle : M + 1 ≤ 5 * q - 1 := by omega
        have h4 : m * (3 * q) ≤ (m + 1) * (2 * q - 1) := by
          have : M + 1 - 3 * q ≤ 2 * q - 1 := by omega
          have := Nat.mul_le_mul_left (m + 1) this
          omega
        have h5 : (m + 1) * (2 * q - 1) + (m + 1) = (m + 1) * (2 * q) := by
          have : 2 * q - 1 + 1 = 2 * q := by omega
          calc (m + 1) * (2 * q - 1) + (m + 1)
              = (m + 1) * ((2 * q - 1) + 1) := (Nat.mul_add_one (m + 1) (2 * q - 1)).symm
            _ = (m + 1) * (2 * q) := by rw [this]
        have h6 : (m + 1) * (2 * q) = (2 * m + 2) * q := by
          rw [← Nat.mul_assoc, show (m + 1) * 2 = 2 * m + 2 by rw [Nat.mul_comm, Nat.mul_add]]
        have h7 : m * (3 * q) = (3 * m) * q := by
          rw [← Nat.mul_assoc, Nat.mul_comm m 3]
        have h8 : (2 * m + 2) * q ≤ (3 * m) * q := Nat.mul_le_mul_right q (by omega)
        omega
      · have hp5 : 5 ≤ p := by omega
        have h4 : (m + 1) * (2 * (M + 1 - p * q)) ≤ (m + 1) * ((p + 1) * q) :=
          Nat.mul_le_mul_left (m + 1) hsub
        have h5 : 2 * ((m + 1) * (M + 1 - p * q)) = (m + 1) * (2 * (M + 1 - p * q)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (m + 1), Nat.mul_assoc]
        have h6 : (m + 1) * ((p + 1) * q) = ((m + 1) * (p + 1)) * q :=
          (Nat.mul_assoc _ _ _).symm
        have h7 : 2 * (m * (p * q)) = (2 * m * p) * q := by
          simp only [Nat.mul_assoc]
        have hlt_coeff : (m + 1) * (p + 1) < 2 * m * p := by
          have hexp : (m + 1) * (p + 1) = m * p + m + p + 1 := by
            rw [Nat.add_mul, one_mul, Nat.mul_add, Nat.mul_one]
            omega
          have hmp : m + p + 1 < m * p := by
            have h2m : 5 * m ≤ m * p := by rw [Nat.mul_comm m p]; exact Nat.mul_le_mul_right m hp5
            have h2p : 2 * p ≤ m * p := Nat.mul_le_mul_right p hm2
            omega
          have h2mp : 2 * m * p = 2 * (m * p) := Nat.mul_assoc 2 m p
          omega
        have h8 : ((m + 1) * (p + 1)) * q < (2 * m * p) * q :=
          Nat.mul_lt_mul_of_pos_right hlt_coeff (by omega)
        omega

/-- Abstract zero-slack partition rigidity: if `W` is partitioned into a singleton block `S` and
`P.card` disjoint pairs `{u, u + d}` (for `u ∈ P`), `A` avoids `d`, and
`|A ∩ W| = S.card + P.card`, then every `s ∈ S` lies in `A` and every `u ∈ P` has
`u ∉ A ↔ u + d ∈ A`. -/
private lemma zero_slack_pair_singleton_rigidity {A W S P : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hfree : ¬ hasNatDiff A d)
    (hS : S ⊆ W)
    (hP : ∀ u ∈ P, u ∈ W ∧ u + d ∈ W)
    (hSP : ∀ u ∈ P, u ∉ S ∧ u + d ∉ S)
    (hPdisj : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u ≠ v + d ∧ u + d ≠ v)
    (hcover : ∀ w ∈ W, w ∈ S ∨ ∃ u ∈ P, w = u ∨ w = u + d)
    (hcard : (A ∩ W).card = S.card + P.card) :
    (∀ s ∈ S, s ∈ A) ∧ (∀ u ∈ P, u ∉ A ↔ u + d ∈ A) := by
  let f : ℕ → Finset ℕ := fun u => A ∩ ({u, u + d} : Finset ℕ)
  have hdisjP : Set.PairwiseDisjoint (P : Set ℕ) f := by
    intro u hu v hv huv
    refine Finset.disjoint_left.2 (fun x hxu hxv => ?_)
    simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    have hd' := hPdisj u hu v hv huv
    omega
  have hdisjSP : Disjoint (A ∩ S) (P.biUnion f) := by
    refine Finset.disjoint_left.2 (fun x hxs hxp => ?_)
    rw [Finset.mem_inter] at hxs
    rcases Finset.mem_biUnion.1 hxp with ⟨u, hu, hxu⟩
    simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hxu
    have hsp := hSP u hu
    rcases hxu.2 with rfl | rfl
    · exact hsp.1 hxs.2
    · exact hsp.2 hxs.2
  have hunion : A ∩ W = (A ∩ S) ∪ P.biUnion f := by
    ext x
    simp only [f, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, hxW⟩
      rcases hcover x hxW with hxS | ⟨u, hu, hxu⟩
      · exact Or.inl ⟨hxA, hxS⟩
      · exact Or.inr ⟨u, hu, hxA, hxu⟩
    · rintro (⟨hxA, hxS⟩ | ⟨u, hu, hxA, hxu⟩)
      · exact ⟨hxA, hS hxS⟩
      · rcases hxu with rfl | rfl
        · exact ⟨hxA, (hP x hu).1⟩
        · exact ⟨hxA, (hP u hu).2⟩
  have hcsum : (A ∩ S).card + ∑ u ∈ P, (f u).card = S.card + P.card := by
    rw [← Finset.card_biUnion hdisjP, ← Finset.card_union_of_disjoint hdisjSP, ← hunion, hcard]
  have hleS : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have hleP : ∀ u ∈ P, (f u).card ≤ 1 := by
    intro u _
    refine Finset.card_le_one.2 (fun x hx y hy => ?_)
    simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
    · rfl
    · exact absurd ⟨x, hx.1, hy.1⟩ hfree
    · exact absurd ⟨y, hy.1, hx.1⟩ hfree
    · rfl
  have hsumP_le : (∑ u ∈ P, (f u).card) ≤ P.card := by
    calc (∑ u ∈ P, (f u).card) ≤ ∑ _u ∈ P, 1 := Finset.sum_le_sum hleP
      _ = P.card := by simp
  have heqS : (A ∩ S).card = S.card := by omega
  have heqP : ∀ u ∈ P, (f u).card = 1 := by
    have h1 : (∑ u ∈ P, (f u).card) = ∑ _u ∈ P, 1 := by
      have : (∑ _u ∈ P, 1) = P.card := by simp
      omega
    exact finset_sum_eq_of_le hleP h1
  refine ⟨?_, ?_⟩
  · have hAS : A ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    intro s hs
    exact (Finset.mem_inter.1 (hAS ▸ hs)).1
  · intro u hu
    constructor
    · intro hnu
      rcases Finset.card_eq_one.1 (heqP u hu) with ⟨w, hw⟩
      have hwmem : w ∈ f u := hw ▸ Finset.mem_singleton_self w
      simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem.2 with rfl | rfl
      · exact absurd hwmem.1 hnu
      · exact hwmem.1
    · exact fun hud huA => hfree ⟨u, huA, hud⟩

/-- Cardinality of `A ∩ {v ≤ N : v % q < a ∨ q - a ≤ v % q}` is `2 * p * a` when `A ⊆ [0, N]` is
mod-`q` uniform and `2 * a ≤ q`. -/
private lemma card_inter_extreme_mod {p q N a : ℕ} (ha : 2 * a < q) {A : Finset ℕ}
    (hbound : ∀ x ∈ A, x ≤ N)
    (hmodq : ∀ r < q, (A.filter (fun x => x % q = r)).card = p) :
    let W := (Finset.range (N + 1)).filter (fun v => v % q < a ∨ q - a ≤ v % q)
    (A ∩ W).card = 2 * p * a := by
  intro W
  let Rset := (Finset.range q).filter (fun r => r < a ∨ q - a ≤ r)
  have hbij : A ∩ W = Rset.biUnion (fun r => A.filter (fun x => x % q = r)) := by
    ext x
    simp only [W, Rset, Finset.mem_inter, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxA, _, hxr⟩
      exact ⟨x % q, ⟨Nat.mod_lt x (by omega), hxr⟩, hxA, rfl⟩
    · rintro ⟨r, ⟨_, hr⟩, hxA, rfl⟩
      exact ⟨hxA, by have := hbound x hxA; omega, hr⟩
  have hdisj : Set.PairwiseDisjoint (Rset : Set ℕ) (fun r => A.filter (fun x => x % q = r)) := by
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_filter.2 (fun _ _ h1 h2 => hne (h1.symm.trans h2))
  have hcR : Rset.card = 2 * a := by
    by_cases ha0 : a = 0
    · subst ha0
      have : Rset = ∅ := by
        ext r
        simp only [Rset, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega
      rw [this, Finset.card_empty]
    · have hsplit : Rset = iccNat 0 (a - 1) ∪ iccNat (q - a) (q - 1) := by
        ext r
        simp only [Rset, Finset.mem_filter, Finset.mem_range, Finset.mem_union, mem_iccNat]
        omega
      rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun x h1 h2 => by
        rw [mem_iccNat] at h1 h2; omega)), card_iccNat, card_iccNat]
      omega
  rw [hbij, Finset.card_biUnion hdisj]
  have hsum : ∀ r ∈ Rset, (A.filter (fun x => x % q = r)).card = p :=
    fun r hr => hmodq r (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, hcR, nsmul_eq_mul]
  change 2 * a * p = 2 * p * a
  rw [Nat.mul_assoc, Nat.mul_comm a p, ← Nat.mul_assoc]

/-- `W_d` extreme-residue helper: for odd `p ≥ 3`, odd `q > p`, `(p * q + 1) / 2 ≤ d`, and
`d < (p + 1) * q / 2`, setting `a = (p + 1) * q / 2 - d` gives `1 ≤ a`, `2 * a < q`, and
`k * q + t + d = (k + (p - 1) / 2) * q + (q - a + t)`. -/
private lemma wd_shift_eq {p q d a : ℕ} (hp3 : 3 ≤ p) (hodd_p : p % 2 = 1)
    (ha_def : a = (p + 1) * q / 2 - d) (hd_lo : (p * q + 1) / 2 ≤ d)
    (hd_hi : d < (p + 1) * q / 2) (k t : ℕ) :
    k * q + t + d = (k + (p - 1) / 2) * q + (q - a + t) := by
  have ha_le : a ≤ q := by
    have : (p + 1) * q = p * q + q := by rw [Nat.add_mul, one_mul]
    omega
  have hd_eq : d = ((p - 1) / 2) * q + (q - a) := by
    have h1 : (p + 1) * q = 2 * (((p + 1) / 2) * q) := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have h2 : (p + 1) * q / 2 = ((p + 1) / 2) * q := by omega
    have h3 : ((p + 1) / 2) * q = ((p - 1) / 2) * q + q := by
      rw [show (p + 1) / 2 = (p - 1) / 2 + 1 by omega, Nat.add_mul, one_mul]
    omega
  rw [hd_eq, Nat.add_mul]
  omega

/-- Zero-slack `W_d`-rigidity at `N = (3p + 1)q / 2 - 2` (for `3 ≤ p < q` odd) and at
`N = (3p + 1)q / 2 - 1` (identical proof with `δ ∈ {0, 1}`). When `δ = 0` (`N = f - 1`),
`p * q + (a - 1) ∈ A` is also forced; when `δ = 1` (`N = f`), all `(k, t)` with `k ≤ p, t < a`
are exact 1-of-2 `d`-pairs. -/
private lemma wd_rigidity {p q d δ : ℕ} (hp3 : 3 ≤ p) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hδ : δ ≤ 1)
    (hd_lo : (p * q + 1) / 2 ≤ d) (hd_hi : d < (p + 1) * q / 2)
    {A : Finset ℕ} (hbound : ∀ x ∈ A, x ≤ (3 * p + 1) * q / 2 - 2 + δ)
    (hmodq : ∀ r < q, (A.filter (fun x => x % q = r)).card = p)
    (hfree : ¬ hasNatDiff A d) :
    let a := (p + 1) * q / 2 - d
    (∀ k : ℕ, p + 1 ≤ k → k ≤ (3 * p - 1) / 2 → ∀ t < a, k * q + t ∈ A) ∧
      (∀ k : ℕ, k ≤ (p - 3) / 2 → ∀ t < a, k * q + (q - a + t) ∈ A) ∧
      (δ = 0 → p * q + (a - 1) ∈ A) ∧
      (∀ k : ℕ, k ≤ p → ∀ t < a, (δ = 0 → k = p → t + 1 < a) →
        (k * q + t ∉ A ↔ k * q + t + d ∈ A)) := by
  have hf_eq : (3 * p + 1) * q / 2 = ((3 * p - 1) / 2) * q + q := by
    have h1 : (3 * p + 1) / 2 = (3 * p - 1) / 2 + 1 := by omega
    have h2 : (3 * p + 1) * q = 2 * (((3 * p + 1) / 2) * q) := by
      rw [← Nat.mul_assoc]; congr 1; omega
    rw [h2, Nat.mul_div_cancel_left _ (by omega), h1, Nat.add_mul, one_mul]
  have hh_eq : (p + 1) * q / 2 = ((p - 1) / 2) * q + q := by
    have h1 : (p + 1) / 2 = (p - 1) / 2 + 1 := by omega
    have h2 : (p + 1) * q = 2 * (((p + 1) / 2) * q) := by
      rw [← Nat.mul_assoc]; congr 1; omega
    rw [h2, Nat.mul_div_cancel_left _ (by omega), h1, Nat.add_mul, one_mul]
  set a := (p + 1) * q / 2 - d with ha_def
  have ha_pos : 1 ≤ a := by omega
  have h2a_lt : 2 * a < q := by
    have hpq_odd : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
    have h2d : p * q + 1 ≤ 2 * d := by omega
    have h2h : 2 * ((p + 1) * q / 2) = p * q + q := by
      have hev : ((p + 1) * q) % 2 = 0 := by
        rw [Nat.mul_mod, odd_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
      have : (p + 1) * q = p * q + q := by rw [Nat.add_mul, one_mul]
      omega
    omega
  set N := (3 * p + 1) * q / 2 - 2 + δ with hs_5
  let W := (Finset.range (N + 1)).filter (fun v => v % q < a ∨ q - a ≤ v % q)
  let S₁ := (iccNat (p + 1) ((3 * p - 1) / 2) ×ˢ Finset.range a).image
    (fun kt => kt.1 * q + kt.2)
  let S₂ := (iccNat 0 ((p - 3) / 2) ×ˢ Finset.range a).image
    (fun kt => kt.1 * q + (q - a + kt.2))
  let S₃ : Finset ℕ := if δ = 0 then {p * q + (a - 1)} else ∅
  let S := S₁ ∪ S₂ ∪ S₃
  let Pfull := (iccNat 0 p ×ˢ Finset.range a).image (fun kt => kt.1 * q + kt.2)
  let P : Finset ℕ := if δ = 0 then Pfull.erase (p * q + (a - 1)) else Pfull
  have hqr_inj : ∀ k₁ r₁ k₂ r₂ : ℕ, r₁ < q → r₂ < q → k₁ * q + r₁ = k₂ * q + r₂ →
      k₁ = k₂ ∧ r₁ = r₂ := by
    intro k₁ r₁ k₂ r₂ hr₁ hr₂ heq
    have hk : k₁ = k₂ := by
      have h1 : (k₁ * q + r₁) / q = k₁ := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₁, add_zero]
      have h2 : (k₂ * q + r₂) / q = k₂ := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr₂, add_zero]
      rw [← h1, ← h2, heq]
    exact ⟨hk, by subst hk; omega⟩
  have hmod_add : ∀ k r : ℕ, r < q → (k * q + r) % q = r := by
    intro k r hr
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hdiv_add : ∀ k r : ℕ, r < q → (k * q + r) / q = k := by
    intro k r hr
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  have hshift : ∀ k t : ℕ, k * q + t + d = (k + (p - 1) / 2) * q + (q - a + t) :=
    wd_shift_eq hp3 hodd_p ha_def hd_lo hd_hi
  have haN_lin : 2 * (a + d) = (p + 1) * q ∧ 2 * (N + 2 - δ) = (3 * p + 1) * q := by
    have h1 : ((p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    have h2 : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    exact (by omega)
  clear ha_def hs_5; clear_value a N
  have hle_bound : ∀ k r : ℕ, k ≤ (3 * p - 1) / 2 → r < q →
      (δ = 0 → k = (3 * p - 1) / 2 → r < q - 1) → k * q + r ≤ N := by
    intro k r hk hr hlast
    by_cases hkeq : k = (3 * p - 1) / 2
    · subst hkeq; omega
    · have hk1 : k + 1 ≤ (3 * p - 1) / 2 := by omega
      have hmul : (k + 1) * q ≤ ((3 * p - 1) / 2) * q := Nat.mul_le_mul_right q hk1
      rw [Nat.add_mul, one_mul] at hmul
      omega
  have hsep : ∀ t < a, t < q ∧ q - a + t < q ∧ a ≤ q - a + t := fun t ht => by
    clear * - ht h2a_lt; omega
  have ha1 : a - 1 < a := Nat.sub_lt ha_pos Nat.one_pos
  have hp_sub : (3 * p - 1) / 2 + 1 - (p + 1) = (p - 1) / 2 ∧
      (p - 3) / 2 + 1 = (p - 1) / 2 ∧ (p - 3) / 2 < p ∧ p < (3 * p - 1) / 2 ∧
      p + (p - 1) / 2 = (3 * p - 1) / 2 := by
    clear * - hp3 hodd_p; omega
  have hinj_L : ∀ s : Finset ℕ, Set.InjOn (fun kt : ℕ × ℕ => kt.1 * q + kt.2)
      ((s ×ˢ Finset.range a : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    fun _ ⟨_, t₁⟩ h₁ ⟨_, t₂⟩ h₂ heq =>
      let e := q_r_eq (hsep t₁ (Finset.mem_range.1 (Finset.mem_product.1 h₁).2)).1
        (hsep t₂ (Finset.mem_range.1 (Finset.mem_product.1 h₂).2)).1 heq
      Prod.ext e.1 e.2
  have hcS1 : S₁.card = ((p - 1) / 2) * a := by
    rw [Finset.card_image_of_injOn (hinj_L _), Finset.card_product, card_iccNat,
      Finset.card_range, hp_sub.1]
  have hcS2 : S₂.card = ((p - 1) / 2) * a := by
    rw [Finset.card_image_of_injOn (fun ⟨_, t₁⟩ h₁ ⟨_, t₂⟩ h₂ heq => by
      have e := q_r_eq (hsep t₁ (Finset.mem_range.1 (Finset.mem_product.1 h₁).2)).2.1
        (hsep t₂ (Finset.mem_range.1 (Finset.mem_product.1 h₂).2)).2.1 heq
      exact Prod.ext e.1 (Nat.add_left_cancel e.2)),
      Finset.card_product, card_iccNat, Finset.card_range, Nat.sub_zero, hp_sub.2.1]
  have hcPfull : Pfull.card = (p + 1) * a := by
    rw [Finset.card_image_of_injOn (hinj_L _), Finset.card_product, card_iccNat,
      Finset.card_range, Nat.sub_zero]
  have hmem_last : p * q + (a - 1) ∈ Pfull :=
    Finset.mem_image.2 ⟨(p, a - 1),
      Finset.mem_product.2 ⟨mem_iccNat.2 ⟨Nat.zero_le _, le_rfl⟩, Finset.mem_range.2 ha1⟩, rfl⟩
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.2 (fun _ h1 h2 => by
    rcases Finset.mem_image.1 h1 with ⟨⟨k₁, t₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨⟨k₂, t₂⟩, h₂, heq⟩
    have ht₁ := Finset.mem_range.1 (Finset.mem_product.1 h₁).2
    have ht₂ := Finset.mem_range.1 (Finset.mem_product.1 h₂).2
    exact Nat.not_lt_of_ge (hsep t₂ ht₂).2.2
      ((q_r_eq (hsep t₂ ht₂).2.1 (hsep t₁ ht₁).1 heq).2.symm ▸ ht₁))
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.2 (fun _ h12 h3 => by
    simp only [S₃] at h3; split_ifs at h3 with hδ0
    · rw [Finset.mem_singleton] at h3; subst h3
      rcases Finset.mem_union.1 h12 with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨⟨k, t⟩, hkt, heq⟩
        have hk := (mem_iccNat.1 (Finset.mem_product.1 hkt).1).1
        have ht := Finset.mem_range.1 (Finset.mem_product.1 hkt).2
        exact absurd (q_r_eq (hsep t ht).1 (hsep _ ha1).1 heq).1 (Nat.ne_of_gt hk)
      · rcases Finset.mem_image.1 h2 with ⟨⟨k, t⟩, hkt, heq⟩
        have ht := Finset.mem_range.1 (Finset.mem_product.1 hkt).2
        exact Nat.not_lt_of_ge (hsep t ht).2.2
          ((q_r_eq (hsep t ht).2.1 (hsep _ ha1).1 heq).2.symm ▸ ha1)
    · exact Finset.notMem_empty _ h3)
  have htot : S.card + P.card = 2 * p * a := by
    have hcS : S.card = S₁.card + S₂.card + S₃.card := by
      rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
    rw [hcS, hcS1, hcS2]
    have hlin : ((p - 1) / 2) * a + ((p - 1) / 2) * a + (p + 1) * a = 2 * p * a := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1; omega
    by_cases hδ0 : δ = 0
    · simp only [S₃, P, hδ0, ↓reduceIte, Finset.card_singleton, Finset.card_erase_of_mem hmem_last,
        hcPfull]
      have hpa : 1 ≤ (p + 1) * a := Nat.mul_pos (by omega) ha_pos
      omega
    · simp only [S₃, P, hδ0, ↓reduceIte, Finset.card_empty, hcPfull, add_zero]
      exact hlin
  have hmemP : ∀ u : ℕ, u ∈ P ↔ ∃ k ≤ p, ∃ t < a,
      (δ = 0 → k = p → t + 1 < a) ∧ u = k * q + t := by
    intro u
    constructor
    · intro hu
      by_cases hδ0 : δ = 0
      · simp only [P, hδ0, ↓reduceIte, Finset.mem_erase] at hu
        rcases Finset.mem_image.1 hu.2 with ⟨⟨k, t⟩, hkt, rfl⟩
        have hk := (mem_iccNat.1 (Finset.mem_product.1 hkt).1).2
        have ht := Finset.mem_range.1 (Finset.mem_product.1 hkt).2
        refine ⟨k, hk, t, ht, fun _ hkp => ?_, rfl⟩
        subst hkp
        by_contra hge
        have : t = a - 1 := by omega
        exact hu.1 (by rw [this])
      · simp only [P, hδ0, ↓reduceIte] at hu
        rcases Finset.mem_image.1 hu with ⟨⟨k, t⟩, hkt, rfl⟩
        exact ⟨k, (mem_iccNat.1 (Finset.mem_product.1 hkt).1).2, t,
          Finset.mem_range.1 (Finset.mem_product.1 hkt).2, fun h => absurd h hδ0, rfl⟩
    · rintro ⟨k, hk, t, ht, hlast, rfl⟩
      have hpf : k * q + t ∈ Pfull :=
        Finset.mem_image.2 ⟨(k, t),
          Finset.mem_product.2 ⟨mem_iccNat.2 ⟨Nat.zero_le _, hk⟩, Finset.mem_range.2 ht⟩, rfl⟩
      by_cases hδ0 : δ = 0
      · simp only [P, hδ0, ↓reduceIte, Finset.mem_erase]
        refine ⟨fun heq => ?_, hpf⟩
        have e := q_r_eq (hsep t ht).1 (hsep _ ha1).1 heq
        have hl := hlast hδ0 e.1; rw [e.2] at hl; clear * - hl; omega
      · simp only [P, hδ0, ↓reduceIte]
        exact hpf
  have hrig := zero_slack_pair_singleton_rigidity (A := A) (W := W) (S := S) (P := P)
    (by omega) hfree
    (by
      intro x hx
      simp only [W, Finset.mem_filter, Finset.mem_range]
      have ht1 : ∀ t < a, t < q - 1 := fun t ht => by clear * - ht h2a_lt; omega
      rcases Finset.mem_union.1 hx with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · rcases Finset.mem_image.1 h1 with ⟨⟨k, t⟩, hkt, rfl⟩
          have hk := mem_iccNat.1 (Finset.mem_product.1 hkt).1
          have ht := Finset.mem_range.1 (Finset.mem_product.1 hkt).2
          exact ⟨Nat.lt_succ_of_le (hle_bound k t hk.2 (hsep t ht).1 (fun _ _ => ht1 t ht)),
            (hmod_add k t (hsep t ht).1).symm ▸ Or.inl ht⟩
        · rcases Finset.mem_image.1 h2 with ⟨⟨k, t⟩, hkt, rfl⟩
          have hk := mem_iccNat.1 (Finset.mem_product.1 hkt).1
          have ht := Finset.mem_range.1 (Finset.mem_product.1 hkt).2
          have hlt' : k < (3 * p - 1) / 2 :=
            lt_of_le_of_lt hk.2 (lt_trans hp_sub.2.2.1 hp_sub.2.2.2.1)
          exact ⟨Nat.lt_succ_of_le (hle_bound k (q - a + t) hlt'.le (hsep t ht).2.1
            (fun _ e => absurd e (Nat.ne_of_lt hlt'))),
            (hmod_add k (q - a + t) (hsep t ht).2.1).symm ▸ Or.inr (Nat.le_add_right _ _)⟩
      · simp only [S₃] at h3; split_ifs at h3 with hδ0
        · rw [Finset.mem_singleton] at h3; subst h3
          exact ⟨Nat.lt_succ_of_le (hle_bound p (a - 1) hp_sub.2.2.2.1.le (hsep _ ha1).1
            (fun _ e => absurd e (Nat.ne_of_lt hp_sub.2.2.2.1))),
            (hmod_add p (a - 1) (hsep _ ha1).1).symm ▸ Or.inl ha1⟩
        · exact absurd h3 (Finset.notMem_empty _))
    (by
      intro u hu; rcases (hmemP u).1 hu with ⟨k, hk, t, ht, hlast, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [W, Finset.mem_filter, Finset.mem_range]
        have hlt' : k < (3 * p - 1) / 2 := lt_of_le_of_lt hk hp_sub.2.2.2.1
        exact ⟨Nat.lt_succ_of_le (hle_bound k t hlt'.le (hsep t ht).1
          (fun _ e => absurd e (Nat.ne_of_lt hlt'))),
          (hmod_add k t (hsep t ht).1).symm ▸ Or.inl ht⟩
      · rw [hshift k t]; simp only [W, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (hle_bound (k + (p - 1) / 2) (q - a + t)
          (hp_sub.2.2.2.2 ▸ Nat.add_le_add_right hk _) (hsep t ht).2.1
          (fun h0 hkeq => by
            have hl := hlast h0 (Nat.add_right_cancel (hkeq.trans hp_sub.2.2.2.2.symm))
            clear * - hl h2a_lt; omega)),
          (hmod_add _ (q - a + t) (hsep t ht).2.1).symm ▸ Or.inr (Nat.le_add_right _ _)⟩)
    (by
      intro u hu; rcases (hmemP u).1 hu with ⟨k, hk, t, ht, hlast, rfl⟩
      refine ⟨fun hs => ?_, ?_⟩
      · rcases Finset.mem_union.1 hs with h12 | h3
        · rcases Finset.mem_union.1 h12 with h1 | h2
          · rcases Finset.mem_image.1 h1 with ⟨⟨k', t'⟩, hkt', heq⟩
            have hk' := (mem_iccNat.1 (Finset.mem_product.1 hkt').1).1
            have ht' := Finset.mem_range.1 (Finset.mem_product.1 hkt').2
            exact Nat.not_le_of_gt (lt_of_le_of_lt hk hk')
              (q_r_eq (hsep t' ht').1 (hsep t ht).1 heq).1.le
          · rcases Finset.mem_image.1 h2 with ⟨⟨k', t'⟩, hkt', heq⟩
            have ht' := Finset.mem_range.1 (Finset.mem_product.1 hkt').2
            exact Nat.not_lt_of_ge (hsep t' ht').2.2
              ((q_r_eq (hsep t' ht').2.1 (hsep t ht).1 heq).2.symm ▸ ht)
        · simp only [S₃] at h3; split_ifs at h3 with hδ0
          · rw [Finset.mem_singleton] at h3
            have e := q_r_eq (hsep t ht).1 (hsep _ ha1).1 h3
            exact absurd (e.2 ▸ hlast hδ0 e.1) (Nat.not_lt_of_ge (by omega))
          · exact Finset.notMem_empty _ h3
      · rw [hshift k t]; intro hs
        rcases Finset.mem_union.1 hs with h12 | h3
        · rcases Finset.mem_union.1 h12 with h1 | h2
          · rcases Finset.mem_image.1 h1 with ⟨⟨k', t'⟩, hkt', heq⟩
            have ht' := Finset.mem_range.1 (Finset.mem_product.1 hkt').2
            exact Nat.not_lt_of_ge (hsep t ht).2.2
              ((q_r_eq (hsep t' ht').1 (hsep t ht).2.1 heq).2 ▸ ht')
          · rcases Finset.mem_image.1 h2 with ⟨⟨k', t'⟩, hkt', heq⟩
            have hk' := (mem_iccNat.1 (Finset.mem_product.1 hkt').1).2
            have ht' := Finset.mem_range.1 (Finset.mem_product.1 hkt').2
            have ek := (q_r_eq (hsep t' ht').2.1 (hsep t ht).2.1 heq).1; omega
        · simp only [S₃] at h3; split_ifs at h3 with hδ0
          · rw [Finset.mem_singleton] at h3
            exact Nat.not_lt_of_ge (hsep t ht).2.2
              ((q_r_eq (hsep t ht).2.1 (hsep _ ha1).1 h3).2.symm ▸ ha1)
          · exact Finset.notMem_empty _ h3)
    (by
      intro u hu v hv _
      rcases (hmemP u).1 hu with ⟨ku, _, tu, htu, _, rfl⟩
      rcases (hmemP v).1 hv with ⟨kv, _, tv, htv, _, rfl⟩
      rw [hshift ku tu, hshift kv tv]
      exact ⟨fun h => Nat.not_lt_of_ge (hsep tv htv).2.2
          ((q_r_eq (hsep tu htu).1 (hsep tv htv).2.1 h).2 ▸ htu),
        fun h => Nat.not_lt_of_ge (hsep tu htu).2.2
          ((q_r_eq (hsep tu htu).2.1 (hsep tv htv).1 h).2.symm ▸ htv)⟩)
    (by
      intro w hw
      simp only [W, Finset.mem_filter, Finset.mem_range] at hw
      have hw1 := hw.1
      set k := w / q
      set r := w % q
      have hrq : r < q := Nat.mod_lt w (by clear * - ha_pos h2a_lt; omega)
      have hw_eq : w = k * q + r := by
        have hd := Nat.div_add_mod w q; rw [Nat.mul_comm q k] at hd; exact hd.symm
      clear_value k r
      have hk_max : k ≤ (3 * p - 1) / 2 := by
        by_contra hgt
        have hm := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
        rw [Nat.succ_mul] at hm
        clear * - hm hw1 hw_eq hf_eq haN_lin hδ; omega
      rcases hw.2 with hra | hrqa
      · by_cases hkp : k ≤ p
        · by_cases hsp : δ = 0 ∧ k = p ∧ r = a - 1
          · exact Or.inl (Finset.mem_union_right _
              (by simp only [S₃, hsp.1, ↓reduceIte, Finset.mem_singleton, hw_eq, hsp.2.1, hsp.2.2]))
          · exact Or.inr ⟨w, (hmemP w).2 ⟨k, hkp, r, hra,
              fun h0 he => by clear * - hra hsp h0 he; omega, hw_eq⟩, Or.inl rfl⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨(k, r), Finset.mem_product.2
              ⟨mem_iccNat.2 ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hkp), hk_max⟩,
               Finset.mem_range.2 hra⟩, hw_eq.symm⟩)))
      · set t := r - (q - a)
        have hta : t < a := by clear * - hrq hrqa h2a_lt; omega
        have hr_eq : r = q - a + t := (Nat.add_sub_of_le hrqa).symm
        clear_value t
        by_cases hklo : k ≤ (p - 3) / 2
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(k, t), Finset.mem_product.2
              ⟨mem_iccNat.2 ⟨Nat.zero_le _, hklo⟩, Finset.mem_range.2 hta⟩,
              by rw [hw_eq, hr_eq]⟩)))
        · right
          set k₀ := k - (p - 1) / 2
          have hk₀ : k₀ ≤ p ∧ k₀ + (p - 1) / 2 = k := by clear * - hklo hk_max hp_sub; omega
          clear_value k₀
          have hlast : δ = 0 → k₀ = p → t + 1 < a := fun h0 hk0p => by
            have hkeq : k = (3 * p - 1) / 2 := hk₀.2 ▸ hk0p ▸ hp_sub.2.2.2.2
            by_contra hge
            have hreq : r = q - 1 := by clear * - hge hta hr_eq h2a_lt; omega
            rw [hkeq, hreq] at hw_eq
            clear * - hw1 hw_eq h0 hf_eq haN_lin; omega
          refine ⟨k₀ * q + t, (hmemP _).2 ⟨k₀, hk₀.1, t, hta, hlast, rfl⟩, Or.inr ?_⟩
          rw [hshift k₀ t, hk₀.2, hw_eq, hr_eq])
    (by rw [card_inter_extreme_mod (by omega) hbound hmodq, htot])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2 t ht
    apply hrig.1
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨(k, t),
      Finset.mem_product.2 ⟨mem_iccNat.2 ⟨hk1, hk2⟩, Finset.mem_range.2 ht⟩, rfl⟩
  · intro k hk t ht
    apply hrig.1
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨(k, t),
      Finset.mem_product.2 ⟨mem_iccNat.2 ⟨Nat.zero_le _, hk⟩, Finset.mem_range.2 ht⟩, rfl⟩
  · intro hδ0
    apply hrig.1
    apply Finset.mem_union_right
    simp only [S₃, hδ0, ↓reduceIte, Finset.mem_singleton]
  · intro k hk t ht hlast
    exact hrig.2 (k * q + t) ((hmemP _).2 ⟨k, hk, t, ht, hlast, rfl⟩)

/-- No two distinct middle gaps can coexist at `N = (3p + 1)q / 2 - 2` (for any odd `3 ≤ p < q`). -/
private lemma no_two_mid_gaps_below {p q d₁ g : ℕ} (hp3 : 3 ≤ p) (hodd_p : p % 2 = 1)
    (hodd_q : q % 2 = 1)
    (hd1_lo : (p * q + 1) / 2 ≤ d₁) (hd1_lt : d₁ < g) (hg_hi : g < (p + 1) * q / 2)
    {A : Finset ℕ} (hbound : ∀ x ∈ A, x ≤ (3 * p + 1) * q / 2 - 2)
    (hmodq : ∀ r < q, (A.filter (fun x => x % q = r)).card = p)
    (hfree1 : ¬ hasNatDiff A d₁) (hfreeg : ¬ hasNatDiff A g) : False := by
  have h1 := wd_rigidity (δ := 0) hp3 hodd_p hodd_q (by omega) hd1_lo (by omega)
    (by simpa only [add_zero] using hbound) hmodq hfree1
  have hg := wd_rigidity (δ := 0) hp3 hodd_p hodd_q (by omega) (by omega) hg_hi
    (by simpa only [add_zero] using hbound) hmodq hfreeg
  dsimp only at h1 hg
  set a₁ := (p + 1) * q / 2 - d₁
  set a₂ := (p + 1) * q / 2 - g
  set J := g - d₁
  have hJ : 1 ≤ J ∧ a₁ = a₂ + J ∧ 1 ≤ a₂ ∧ d₁ + J = g ∧ a₂ + g = (p + 1) * q / 2 ∧ a₁ ≤ q := by
    have hpq1 : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
    have h2h : 2 * ((p + 1) * q / 2) = p * q + q := by
      have h1' : (p + 1) * q = p * q + q := by rw [Nat.add_mul, one_mul]
      have h2' : ((p + 1) * q) % 2 = 0 := by
        rw [Nat.mul_mod, odd_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
      clear * - h1' h2'; omega
    clear * - hd1_lo hd1_lt hg_hi hpq1 h2h; omega
  have hh_eq : (p + 1) * q / 2 = ((p - 1) / 2) * q + q := by
    have h2 : (p + 1) * q = 2 * (((p + 1) / 2) * q) := by
      rw [← Nat.mul_assoc]; congr 1; clear * - hodd_p; omega
    have h3 : (p + 1) / 2 = (p - 1) / 2 + 1 := by clear * - hp3 hodd_p; omega
    rw [h2, Nat.mul_div_cancel_left _ (leRfl rfl), h3, Nat.add_mul, one_mul]
  have hp_eq : p * q = ((p - 1) / 2) * q + ((p + 1) * q / 2) := by
    rw [hh_eq, ← Nat.add_assoc, ← Nat.add_mul,
      show ((p - 1) / 2 + (p - 1) / 2) * q + q = ((p - 1) / 2 + (p - 1) / 2 + 1) * q by
        rw [Nat.add_mul ((p - 1) / 2 + (p - 1) / 2) 1 q, one_mul],
      show (p - 1) / 2 + (p - 1) / 2 + 1 = p by clear * - hp3 hodd_p; omega]
  have hp_half : (p - 1) / 2 < p := by clear * - hp3; omega
  have hdesc1 : ∀ t : ℕ, t < a₂ → p * q + t ∈ A → p * q + (t % J) ∈ A := fun t => by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht hmem
      by_cases hlt : t < J
      · rwa [Nat.mod_eq_of_lt hlt]
      · have hnot : p * q + (t - J) + g ∉ A := by
          rw [show p * q + (t - J) + g = p * q + t + d₁ by
            clear_value a₁ a₂ J; clear * - hlt hJ; omega]
          exact fun h => hfree1 ⟨p * q + t, hmem, h⟩
        have hprev : p * q + (t - J) ∈ A := by
          by_contra hn
          exact hnot ((hg.2.2.2 p le_rfl (t - J) (by clear_value a₁ a₂ J; clear * - ht hJ; omega)
            (fun _ _ => by clear_value a₁ a₂ J; clear * - ht hlt hJ; omega)).1 hn)
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)]
        exact ih (t - J) (by clear_value a₁ a₂ J; clear * - hlt hJ; omega)
          (by clear_value a₁ a₂ J; clear * - ht hJ; omega) hprev
  set r₀ := (a₂ - 1) % J
  have hr₀_mem : p * q + r₀ ∈ A :=
    hdesc1 (a₂ - 1) (Nat.sub_lt hJ.2.2.1 Nat.one_pos) (hg.2.2.1 rfl)
  have hr₀_bd : r₀ < J ∧ r₀ < a₂ :=
    ⟨Nat.mod_lt _ hJ.1, (Nat.mod_le _ _).trans_lt (Nat.sub_lt hJ.2.2.1 Nat.one_pos)⟩
  clear_value r₀
  let t₁ := r₀ + a₂
  have ht₁_not : ((p - 1) / 2) * q + t₁ ∉ A := fun hmem =>
    hfreeg ⟨((p - 1) / 2) * q + t₁, hmem, by
      rwa [show ((p - 1) / 2) * q + t₁ + g = p * q + r₀ by
        dsimp only [t₁]; clear_value a₁ a₂ J; clear * - hJ hp_eq; omega]⟩
  have hdesc2 : ∀ t : ℕ, t < a₁ → ((p - 1) / 2) * q + t ∉ A →
      ((p - 1) / 2) * q + (t % J) ∉ A := fun t => by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht hnot
      by_cases hlt : t < J
      · rwa [Nat.mod_eq_of_lt hlt]
      · have hup : ((p - 1) / 2) * q + t + d₁ ∈ A :=
          (h1.2.2.2 ((p - 1) / 2) hp_half.le t ht
            (fun _ e => absurd e (Nat.ne_of_lt hp_half))).1 hnot
        have hnext : ((p - 1) / 2) * q + (t - J) ∉ A := fun hmem =>
          hfreeg ⟨((p - 1) / 2) * q + (t - J), hmem, by
            rwa [show ((p - 1) / 2) * q + (t - J) + g = ((p - 1) / 2) * q + t + d₁ by
              clear_value a₁ a₂ J; clear * - hlt hJ; omega]⟩
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)]
        exact ih (t - J) (by clear_value a₁ a₂ J; clear * - hlt hJ; omega)
          (by clear_value a₁ a₂ J; clear * - ht hJ; omega) hnext
  set tₛ := t₁ % J
  have htₛ_lt : tₛ < J := Nat.mod_lt _ hJ.1
  have htₛ_not : ((p - 1) / 2) * q + tₛ ∉ A :=
    hdesc2 t₁ (by dsimp only [t₁]; clear_value a₁ a₂ J; clear * - hr₀_bd hJ; omega) ht₁_not
  clear_value tₛ
  have htₛ_up : ((p - 1) / 2) * q + tₛ + d₁ ∈ A :=
    (h1.2.2.2 ((p - 1) / 2) hp_half.le tₛ
      (by clear_value a₁ a₂ J; clear * - htₛ_lt hJ; omega)
      (fun _ e => absurd e (Nat.ne_of_lt hp_half))).1 htₛ_not
  have hlow_in : ((p - 3) / 2) * q + (q - a₁ + (tₛ + a₂)) ∈ A :=
    h1.2.1 ((p - 3) / 2) le_rfl (tₛ + a₂) (by clear_value a₁ a₂ J; clear * - htₛ_lt hJ; omega)
  clear_value a₁ a₂ J
  apply hfreeg ⟨((p - 3) / 2) * q + (q - a₁ + (tₛ + a₂)), hlow_in, ?_⟩
  have hqstep : ((p - 1) / 2) * q = ((p - 3) / 2) * q + q := by
    rw [show (p - 1) / 2 = (p - 3) / 2 + 1 by clear * - hp3; omega, Nat.add_mul, one_mul]
  have heq : ((p - 3) / 2) * q + (q - a₁ + (tₛ + a₂)) + g = ((p - 1) / 2) * q + tₛ + d₁ := by
    clear * - hqstep hJ; omega
  rwa [heq]

/-- Universal large-gap floor: if `A ⊆ [0, M]` satisfies `¬ hasNatDiff A d` (with `1 ≤ d`,
`2 * d ≤ M + 1 < 4 * d`) and `¬ hasNatDiff A k` (with `|A| ≤ k ≤ M`), then
`2 * |A| + 2 * d ≤ k + (M + 1)`. -/
private lemma large_gap_floor {A : Finset ℕ} {M d k : ℕ} (hbound : ∀ a ∈ A, a ≤ M)
    (hd1 : 1 ≤ d) (h2d : 2 * d < M + 1) (h4d : M + 1 < 4 * d) (hfreed : ¬ hasNatDiff A d)
    (hk_lo : A.card ≤ k) (hk_hi : k ≤ M) (h3k : 2 * d + (M + 1) < 3 * A.card)
    (hfreek : ¬ hasNatDiff A k) :
    2 * A.card + 2 * d ≤ k + (M + 1) := by
  let miss : ℕ → ℕ := fun x => if x ∈ A then 0 else 1
  have hmiss_pair : ∀ x : ℕ, 1 ≤ miss x + miss (x + k) := by
    intro x; dsimp only [miss]
    by_cases h1 : x ∈ A
    · rw [if_pos h1, if_neg (fun h2 => hfreek ⟨x, h1, h2⟩)]
    · rw [if_neg h1]; omega
  have hsum_A : A.card = ∑ r ∈ Finset.range d, (A.filter (fun x => x % d = r)).card := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne =>
      Finset.disjoint_filter.2 (fun _ _ h1 h2 => hne (h1.symm.trans h2)))]
    congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hx => ⟨x % d, Nat.mod_lt x hd1, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have h2_le : ∀ r : ℕ, (A ∩ ({r, r + d} : Finset ℕ)).card ≤ 1 := by
    intro r; by_contra hgt
    have hcard2 : ({r, r + d} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (show ({r, r + d} : Finset ℕ).card ≤ (A ∩ {r, r + d}).card by omega)
    have hsub : ({r, r + d} : Finset ℕ) ⊆ A := fun x hx => (Finset.mem_inter.1 (heq ▸ hx)).1
    exact hfreed ⟨r, hsub (by simp), hsub (by simp)⟩
  have h3_wt : ∀ r : ℕ,
      2 * (A ∩ ({r, r + d, r + 2 * d} : Finset ℕ)).card + (miss r + miss (r + 2 * d)) ≤ 4 := by
    intro r
    have h3 := three_chain_le_two hd1 hfreed r
    have hle2 : (A ∩ ({r, r + d, r + 2 * d} : Finset ℕ)).card ≤ 2 := h3.1
    by_cases hc2 : (A ∩ ({r, r + d, r + 2 * d} : Finset ℕ)).card = 2
    · rcases h3.2 hc2 with ⟨hr0, _, hr2⟩
      dsimp only [miss]; rw [hc2, if_pos hr0, if_pos hr2]
    · have hc1 : (A ∩ ({r, r + d, r + 2 * d} : Finset ℕ)).card ≤ 1 := by omega
      have hm1 : miss r ≤ 1 := by dsimp only [miss]; split_ifs <;> exact leRfl rfl
      have hm2 : miss (r + 2 * d) ≤ 1 := by dsimp only [miss]; split_ifs <;> exact leRfl rfl
      omega
  have h4_le : ∀ r : ℕ, (A ∩ ({r, r + d, r + 2 * d, r + 3 * d} : Finset ℕ)).card ≤ 2 := by
    intro r
    have hun : A ∩ ({r, r + d, r + 2 * d, r + 3 * d} : Finset ℕ) ⊆
        (A ∩ ({r, r + d} : Finset ℕ)) ∪ (A ∩ ({r + 2 * d, (r + 2 * d) + d} : Finset ℕ)) := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      rcases hx with ⟨hxA, h1 | h2 | h3 | h4⟩
      · exact Or.inl ⟨hxA, Or.inl h1⟩
      · exact Or.inl ⟨hxA, Or.inr h2⟩
      · exact Or.inr ⟨hxA, Or.inl h3⟩
      · exact Or.inr ⟨hxA, Or.inr (by omega)⟩
    exact (Finset.card_le_card hun).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (h2_le r) (h2_le (r + 2 * d))))
  have hfil_sub : ∀ r < d, A.filter (fun x => x % d = r) ⊆
      A ∩ ({r, r + d, r + 2 * d, r + 3 * d} : Finset ℕ) := by
    intro r _ x hx
    rcases Finset.mem_filter.1 hx with ⟨hxA, hxm⟩
    have hxM := hbound x hxA
    have hxd := Nat.div_add_mod x d
    generalize x / d = qx at hxd
    have hqx : qx ≤ 3 := by
      by_contra hgt; have := Nat.mul_le_mul_left d (show 4 ≤ qx by omega); omega
    refine Finset.mem_inter.2 ⟨hxA, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    clear * - hxm hxd hqx
    rcases (show qx = 0 ∨ qx = 1 ∨ qx = 2 ∨ qx = 3 by omega) with
      rfl | rfl | rfl | rfl <;> omega
  have hshift_lb : ∀ lo hi : ℕ,
      (2 * d ≤ k → (hi - (k - 2 * d)) - lo ≤
        (∑ r ∈ iccNat lo (hi - 1), miss r) + (∑ r ∈ iccNat lo (hi - 1), miss (r + 2 * d))) ∧
      (k < 2 * d → (hi - (2 * d - k)) - lo ≤
        (∑ r ∈ iccNat lo (hi - 1), miss r) + (∑ r ∈ iccNat lo (hi - 1), miss (r + 2 * d))) := by
    intro lo hi
    constructor
    · intro h2dk
      by_cases hne : lo < hi - (k - 2 * d)
      · set b := hi - (k - 2 * d) - 1
        have hb : b ≤ hi - 1 ∧ b + 1 - lo = hi - (k - 2 * d) - lo := by omega
        have h1 : ∑ r ∈ iccNat lo b, miss r ≤ ∑ r ∈ iccNat lo (hi - 1), miss r :=
          Finset.sum_le_sum_of_subset (fun r hr => by rw [mem_iccNat] at hr ⊢; omega)
        have h2 : ∑ r ∈ iccNat lo b, miss (r + k) ≤
            ∑ s ∈ iccNat lo (hi - 1), miss (s + 2 * d) := by
          have himg : (iccNat lo b).image (fun r => r + (k - 2 * d)) ⊆ iccNat lo (hi - 1) := by
            intro s hs; rcases Finset.mem_image.1 hs with ⟨r, hr, rfl⟩
            rw [mem_iccNat] at hr ⊢; omega
          refine le_trans ?_ (Finset.sum_le_sum_of_subset himg)
          rw [Finset.sum_image (fun x _ y _ h => by omega)]
          exact le_of_eq (Finset.sum_congr rfl
            (fun r _ => congrArg miss (by omega : r + k = r + (k - 2 * d) + 2 * d)))
        have h3 : hi - (k - 2 * d) - lo ≤ ∑ r ∈ iccNat lo b, (miss r + miss (r + k)) := by
          calc hi - (k - 2 * d) - lo = ∑ _r ∈ iccNat lo b, (1 : ℕ) := by
                rw [Finset.sum_const, card_iccNat, hb.2]; exact (Nat.mul_one _).symm
            _ ≤ ∑ r ∈ iccNat lo b, (miss r + miss (r + k)) :=
                Finset.sum_le_sum (fun r _ => hmiss_pair r)
        rw [Finset.sum_add_distrib] at h3; omega
      · omega
    · intro hlt
      by_cases hne : lo < hi - (2 * d - k)
      · set b := hi - (2 * d - k) - 1
        have hb : b ≤ hi - 1 ∧ b + 1 - lo = hi - (2 * d - k) - lo := by omega
        have h1 : ∑ r ∈ iccNat lo b, miss (r + (2 * d - k)) ≤
            ∑ s ∈ iccNat lo (hi - 1), miss s := by
          have himg : (iccNat lo b).image (fun r => r + (2 * d - k)) ⊆ iccNat lo (hi - 1) := by
            intro s hs; rcases Finset.mem_image.1 hs with ⟨r, hr, rfl⟩
            rw [mem_iccNat] at hr ⊢; omega
          refine le_trans ?_ (Finset.sum_le_sum_of_subset himg)
          rw [Finset.sum_image (fun x _ y _ h => by omega)]
        have h2 : ∑ r ∈ iccNat lo b, miss (r + 2 * d) ≤
            ∑ r ∈ iccNat lo (hi - 1), miss (r + 2 * d) :=
          Finset.sum_le_sum_of_subset (fun r hr => by rw [mem_iccNat] at hr ⊢; omega)
        have h3 : hi - (2 * d - k) - lo ≤
            ∑ r ∈ iccNat lo b, (miss (r + (2 * d - k)) + miss (r + 2 * d)) := by
          calc hi - (2 * d - k) - lo = ∑ _r ∈ iccNat lo b, (1 : ℕ) := by
                rw [Finset.sum_const, card_iccNat, hb.2]; exact (Nat.mul_one _).symm
            _ ≤ ∑ r ∈ iccNat lo b, (miss (r + (2 * d - k)) + miss (r + 2 * d)) :=
                Finset.sum_le_sum (fun r _ => by
                  have hp := hmiss_pair (r + (2 * d - k))
                  rwa [show r + (2 * d - k) + k = r + 2 * d by omega] at hp)
        rw [Finset.sum_add_distrib] at h3; omega
      · omega
  have hsum_2A : ∑ r ∈ Finset.range d, 2 * (A.filter (fun x => x % d = r)).card = 2 * A.card := by
    rw [Finset.sum_congr rfl (fun r _ => Nat.two_mul _), Finset.sum_add_distrib, hsum_A,
      ← Nat.two_mul]
  by_cases h3d : M + 1 ≤ 3 * d
  · have htot : ∑ r ∈ Finset.range d, (2 * (A.filter (fun x => x % d = r)).card +
        if r < M + 1 - 2 * d then miss r + miss (r + 2 * d) else 0) ≤
        ∑ r ∈ Finset.range d, (if r < M + 1 - 2 * d then 4 else 2) := by
      refine Finset.sum_le_sum (fun r hr => ?_)
      have hsub0 := hfil_sub r (Finset.mem_range.1 hr)
      split_ifs with hrL
      · have hsub3 : A.filter (fun x => x % d = r) ⊆ A ∩ ({r, r + d, r + 2 * d} : Finset ℕ) := by
          intro x hx
          have hxM := hbound x (Finset.mem_filter.1 hx).1
          have h4 := hsub0 hx
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
          refine ⟨h4.1, ?_⟩; have c := h4.2; clear * - c hxM h3d
          rcases c with rfl | rfl | rfl | rfl <;> omega
        exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub3)) _).trans
          (h3_wt r)
      · have hsub2 : A.filter (fun x => x % d = r) ⊆ A ∩ ({r, r + d} : Finset ℕ) := by
          intro x hx
          have hxM := hbound x (Finset.mem_filter.1 hx).1
          have h4 := hsub0 hx
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
          refine ⟨h4.1, ?_⟩; have c := h4.2; clear * - c hxM hrL
          rcases c with rfl | rfl | rfl | rfl <;> omega
        have := h2_le r; have := Finset.card_le_card hsub2; omega
    have hsp :
        Finset.range d = iccNat 0 (M + 1 - 2 * d - 1) ∪ iccNat (M + 1 - 2 * d) (d - 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, mem_iccNat]; omega
    have hdj : Disjoint (iccNat 0 (M + 1 - 2 * d - 1)) (iccNat (M + 1 - 2 * d) (d - 1)) :=
      Finset.disjoint_left.2 (fun r h1 h2 => by rw [mem_iccNat] at h1 h2; omega)
    have hlhs : (∑ r ∈ Finset.range d, if r < M + 1 - 2 * d then miss r + miss (r + 2 * d)
        else 0) = (∑ r ∈ iccNat 0 (M + 1 - 2 * d - 1), miss r) +
          (∑ r ∈ iccNat 0 (M + 1 - 2 * d - 1), miss (r + 2 * d)) := by
      rw [hsp, Finset.sum_union hdj,
        Finset.sum_congr rfl (fun r hr => if_pos (by have := mem_iccNat.1 hr; omega)),
        Finset.sum_congr rfl (fun r hr => if_neg (by have := mem_iccNat.1 hr; omega)),
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
    have hrhs : (∑ r ∈ Finset.range d, if r < M + 1 - 2 * d then 4 else 2) =
        2 * (M + 1) - 2 * d := by
      rw [hsp, Finset.sum_union hdj,
        Finset.sum_congr rfl (fun r hr => if_pos (by have := mem_iccNat.1 hr; omega)),
        Finset.sum_congr rfl (fun r hr => if_neg (by have := mem_iccNat.1 hr; omega)),
        Finset.sum_const, Finset.sum_const, card_iccNat, card_iccNat]
      change (M + 1 - 2 * d - 1 + 1 - 0) * 4 + (d - 1 + 1 - (M + 1 - 2 * d)) * 2 =
        2 * (M + 1) - 2 * d
      clear * - h2d h3d; omega
    rw [Finset.sum_add_distrib, hsum_2A, hlhs, hrhs] at htot
    have hsh := hshift_lb 0 (M + 1 - 2 * d)
    by_cases h2dk : 2 * d ≤ k
    · have hs' := hsh.1 h2dk; clear * - htot hs' h2dk hk_hi h2d; omega
    · have hs' := hsh.2 (Nat.lt_of_not_ge h2dk)
      clear * - htot hs' h2dk hk_lo h3k h2d; omega
  · have htot : ∑ r ∈ Finset.range d, (2 * (A.filter (fun x => x % d = r)).card +
        if M + 1 - 3 * d ≤ r then miss r + miss (r + 2 * d) else 0) ≤ 4 * d := by
      calc ∑ r ∈ Finset.range d, (2 * (A.filter (fun x => x % d = r)).card +
              if M + 1 - 3 * d ≤ r then miss r + miss (r + 2 * d) else 0)
          ≤ ∑ _r ∈ Finset.range d, 4 := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hsub0 := hfil_sub r (Finset.mem_range.1 hr)
            split_ifs with hrL
            · have hsub3 : A.filter (fun x => x % d = r) ⊆
                  A ∩ ({r, r + d, r + 2 * d} : Finset ℕ) := by
                intro x hx
                have hxM := hbound x (Finset.mem_filter.1 hx).1
                have h4 := hsub0 hx
                simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
                refine ⟨h4.1, ?_⟩; have c := h4.2; clear * - c hxM hrL
                rcases c with rfl | rfl | rfl | rfl <;> omega
              exact (Nat.add_le_add_right
                (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub3)) _).trans
                (h3_wt r)
            · have := h4_le r; have := Finset.card_le_card hsub0; omega
        _ = 4 * d := by
            rw [Finset.sum_const, Finset.card_range]; exact Nat.mul_comm d 4
    have hsp : Finset.range d = iccNat 0 (M + 1 - 3 * d - 1) ∪ iccNat (M + 1 - 3 * d) (d - 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, mem_iccNat]; omega
    have hdj : Disjoint (iccNat 0 (M + 1 - 3 * d - 1)) (iccNat (M + 1 - 3 * d) (d - 1)) :=
      Finset.disjoint_left.2 (fun r h1 h2 => by rw [mem_iccNat] at h1 h2; omega)
    have hlhs : (∑ r ∈ Finset.range d, if M + 1 - 3 * d ≤ r then miss r + miss (r + 2 * d)
        else 0) = (∑ r ∈ iccNat (M + 1 - 3 * d) (d - 1), miss r) +
          (∑ r ∈ iccNat (M + 1 - 3 * d) (d - 1), miss (r + 2 * d)) := by
      rw [hsp, Finset.sum_union hdj,
        Finset.sum_congr rfl (fun r hr => if_neg (by have := mem_iccNat.1 hr; omega)),
        Finset.sum_congr rfl (fun r hr => if_pos (by have := mem_iccNat.1 hr; omega)),
        Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib, hsum_2A, hlhs] at htot
    have hsh := hshift_lb (M + 1 - 3 * d) d
    by_cases h2dk : 2 * d ≤ k
    · have hs' := hsh.1 h2dk; clear * - htot hs' h2dk hk_hi h3d h4d; omega
    · have hs' := hsh.2 (Nat.lt_of_not_ge h2dk)
      clear * - htot hs' h2dk hk_lo h3k h3d h4d; omega

/-- Master upper/lower witness step: if `A ⊆ [0, M]` has `0 ∈ A`, `¬ HasUniqueNatOverlapPoint A`,
and every missing positive difference in `[1, kmin - 1]` lies in `[d₁, d₂]` (with
`1 ≤ d₁ ≤ d₂ < kmin` and `d₁, d₂` both missing). Then:
(1) for every `z ∈ A` with `M + 1 ≤ z + d₁ + d₂` and `z + d₂ < kmin`, there exists `z' ∈ A` with
    `z + 1 ≤ z'` and `z' ≤ z + (d₂ - d₁)`;
(2) for every `z ∈ A` with `d₂ ≤ z`, `z + kmin ≥ d₂ + M + 1`, and `z < d₁ + d₂`, there exists
    `z' ∈ A` with `z ≤ z' + (d₂ - d₁)` and `z' + 1 ≤ z`. -/
private lemma gap_interval_step {A : Finset ℕ} {M d₁ d₂ kmin : ℕ}
    (hbound : ∀ a ∈ A, a ≤ M) (h0 : 0 ∈ A) (hno : ¬ HasUniqueNatOverlapPoint A)
    (hd1 : 1 ≤ d₁) (hd12 : d₁ ≤ d₂) (hfreed2 : ¬ hasNatDiff A d₂)
    (honly : ∀ u : ℕ, 1 ≤ u → u < kmin → ¬ hasNatDiff A u → d₁ ≤ u ∧ u ≤ d₂) :
    (∀ z ∈ A, M + 1 ≤ z + d₁ + d₂ → z + d₂ < kmin →
      ∃ z' ∈ A, z + 1 ≤ z' ∧ z' ≤ z + (d₂ - d₁)) ∧
    (∀ z ∈ A, d₂ ≤ z → d₂ + M + 1 ≤ z + kmin → z < d₁ + d₂ →
      ∃ z' ∈ A, z ≤ z' + (d₂ - d₁) ∧ z' + 1 ≤ z) := by
  have hinD : ∀ w : ℤ, w.natAbs < kmin → ¬ (d₁ ≤ w.natAbs ∧ w.natAbs ≤ d₂) → inDiff A w := by
    intro w hw hnot
    rw [inDiff_nat_abs]
    by_cases hw0 : w.natAbs = 0
    · rw [hw0]; exact inDiff_zero ⟨0, h0⟩
    · rw [inDiff_ofNat_iff]
      by_contra hnf
      exact hnot (honly w.natAbs (by omega) hw hnf)
  constructor
  · intro z hz hlo hhi
    by_contra hstep
    apply hno
    refine hasUniqueNatOverlapPoint_of_witness (z + d₂) z hz ?_ ?_
    · have : ((z + d₂ : ℕ) : ℤ) - (z : ℤ) = (d₂ : ℤ) := by omega
      rw [this, inDiff_ofNat_iff]; exact hfreed2
    · intro a ha hne
      have haM := hbound a ha
      have hzM := hbound z hz
      apply hinD
      · omega
      · rintro ⟨h1, h2⟩
        apply hstep
        refine ⟨a, ha, ?_, ?_⟩ <;> omega
  · intro z hz hzd2 hlo hhi
    by_contra hstep
    apply hno
    refine hasUniqueNatOverlapPoint_of_witness (z - d₂) z hz ?_ ?_
    · have : ((z - d₂ : ℕ) : ℤ) - (z : ℤ) = -(d₂ : ℤ) := by omega
      rw [this]
      intro hD
      have := inDiff_neg hD
      rw [neg_neg, inDiff_ofNat_iff] at this
      exact hfreed2 this
    · intro a ha hne
      have haM := hbound a ha
      have hzM := hbound z hz
      apply hinD
      · omega
      · rintro ⟨h1, h2⟩
        apply hstep
        refine ⟨a, ha, ?_, ?_⟩ <;> omega

/-- Immediate corollary for singleton middle gap (`d₁ = d₂`): if `kmin = 2 * |A| + 2 * d₁ - (M + 1)`
satisfies `max d₁ (d₁ + M + 1 - kmin) ≤ kmin - d₁`, then `A` contains no element of
`[M + 1 - 2 * d₁, 2 * d₁ - 1]`. -/
private lemma singleton_mid_gap_disjoint {A : Finset ℕ} {M d₁ kmin : ℕ}
    (hbound : ∀ a ∈ A, a ≤ M) (h0 : 0 ∈ A) (hno : ¬ HasUniqueNatOverlapPoint A)
    (hd1 : 1 ≤ d₁) (hfreed1 : ¬ hasNatDiff A d₁)
    (honly : ∀ u : ℕ, 1 ≤ u → u < kmin → ¬ hasNatDiff A u → u = d₁)
    (hover1 : 2 * d₁ ≤ kmin) (hover2 : 2 * d₁ + M + 1 ≤ 2 * kmin) :
    ∀ z ∈ A, M + 1 ≤ z + 2 * d₁ → z < 2 * d₁ → False := by
  have hstep := gap_interval_step (d₁ := d₁) (d₂ := d₁) (kmin := kmin)
    hbound h0 hno hd1 le_rfl hfreed1
    (fun u hu1 hu2 hnf => by have := honly u hu1 hu2 hnf; exact (by omega))
  intro z hz hlo hhi
  by_cases hzup : z + d₁ < kmin
  · rcases hstep.1 z hz (by omega) hzup with ⟨z', _, h1, h2⟩; omega
  · rcases hstep.2 z hz (by omega) (by omega) (by omega) with ⟨z', _, h1, h2⟩; omega

/-- Universal lower bound for all distinct odd primes `3 ≤ p < q`: every admissible set
`A ⊆ [0, (3p + 1)q / 2 - 2]` satisfies `HasUniqueNatOverlapPoint A`. -/
theorem odd_prime_universal_lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) {A : Finset ℕ}
    (hA : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 2) A) :
    HasUniqueNatOverlapPoint A := by
  by_contra hno
  have hodd_p : p % 2 = 1 := prime_odd_of_ge hp hp3
  have hodd_q : q % 2 = 1 := prime_odd_of_ge hq (le_trans hp3 (Nat.le_of_lt hpq))
  set N := (3 * p + 1) * q / 2 - 2 with hs_16
  have h2f : 2 * ((3 * p + 1) * q / 2) = (3 * p + 1) * q := by
    have : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    omega
  have h2h : 2 * ((p + 1) * q / 2) = (p + 1) * q := by
    have : ((p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    omega
  have hpq_eq : (3 * p + 1) * q = 2 * (p * q) + (p + 1) * q := by
    rw [← Nat.mul_assoc 2 p q]
    have : 3 * p + 1 = 2 * p + (p + 1) := by omega
    rw [this, Nat.add_mul]
  rcases hA with ⟨hbound, h0, hcard, _, hmodq⟩
  rcases least_missing_natDiff hbound h0 hno with ⟨d₁, hd1, h2d1, hfree1, hmin1⟩
  have hN_pos : p * q ≤ N := by
    have : p * q + 2 * q ≤ (3 * p + 1) * q / 2 := by
      have : 2 * (p * q + 2 * q) = (2 * p + 4) * q := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
      have : (2 * p + 4) * q ≤ (3 * p + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    omega
  have hd1_split := odd_prime_gap_split (M := N) (d := d₁) hp3 hodd_p hodd_q hpq
    (by omega) (fun _ => by omega) hbound hcard hd1 (by omega) hfree1
  have hd1_mid : (p * q + 1) / 2 ≤ d₁ ∧ d₁ < (p + 1) * q / 2 := by
    rcases hd1_split with ⟨hlo, hhi⟩ | hge
    · exact ⟨hlo, by omega⟩
    · exfalso
      have : 2 * (p * q) ≤ N := by omega
      have : (3 * p + 1) * q < 4 * (p * q) := by
        rw [← Nat.mul_assoc 4 p q]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
  set kmin := 2 * (p * q) + 2 * d₁ - (N + 1) with hs_17
  have hN_lin : 2 * (N + 2) = 2 * (p * q) + (p + 1) * q ∧
      2 * (N + 2) = (3 * p + 1) * q ∧ p * q + 1 ≤ 2 * d₁ ∧ 2 * d₁ + 2 ≤ (p + 1) * q ∧
      kmin = 2 * (p * q) + 2 * d₁ - (N + 1) := by
    have hpq1 : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
    clear * - hs_16 hs_17 h2f h2h hpq_eq hd1_mid hp3 hpq hodd_p hodd_q hpq1; omega
  have honly : ∀ u : ℕ, 1 ≤ u → u < kmin → ¬ hasNatDiff A u → u = d₁ := by
    intro u hu1 hult hnfu
    by_cases hud1 : u < d₁
    · exact absurd (hmin1 u hu1 hud1) hnfu
    · by_cases hueq : u = d₁
      · exact hueq
      · exfalso
        have huN : u ≤ N := by clear_value N kmin; clear * - hult hN_lin; omega
        rcases odd_prime_gap_split (M := N) (d := u) hp3 hodd_p hodd_q hpq
            (by omega) (fun _ => by omega) hbound hcard hu1 huN hnfu with ⟨hlo, hhi⟩ | hge
        · exact no_two_mid_gaps_below hp3 hodd_p hodd_q hd1_mid.1 (by omega) (by omega)
            hbound hmodq hfree1 hnfu
        · have hfl := large_gap_floor hbound hd1 (by omega)
            (by
              have : (3 * p + 1) * q < 4 * (p * q) := by
                rw [← Nat.mul_assoc 4 p q]
                exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega)
            hfree1 (by rw [hcard]; exact hge) huN
            (by
              have h5 : (5 * p + 3) * q ≤ (6 * p) * q :=
                Nat.mul_le_mul_right q (by clear * - hp3; omega)
              rw [Nat.mul_assoc 6 p q] at h5
              have h7 : 3 * ((3 * p + 1) * q) = (5 * p + 3) * q + 4 * (p * q) := by
                rw [← Nat.mul_assoc 4 p q, ← Nat.add_mul, ← Nat.mul_assoc]
                congr 1; clear * -; omega
              clear_value N kmin; clear * - h5 h7 hN_lin hcard; omega)
            hnfu
          rw [hcard] at hfl
          clear_value N kmin; clear * - hfl hult hN_lin; omega
  have h4d1 : (p * q + 1) ≤ 2 * d₁ := by
    have : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
    omega
  have hN_le_2pq : N + 1 ≤ 2 * (p * q) := by
    have : (3 * p + 1) * q ≤ (4 * p) * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.mul_assoc 4 p q] at this; omega
  have hkmin_def : kmin + (N + 1) = 2 * (p * q) + 2 * d₁ := by omega
  have hover1 : 2 * d₁ ≤ kmin := by omega
  have hover2 : 2 * d₁ + N + 1 ≤ 2 * kmin := by
    have h1 : 3 * (p * q) + (3 * p + 1) * q = (6 * p + 1) * q := by
      rw [← Nat.mul_assoc 3 p q, ← Nat.add_mul]; congr 1; omega
    have h2 : 3 * (N + 1) ≤ 3 * ((3 * p + 1) * q / 2) := by omega
    have h3 : (9 * p + 3) * q ≤ (10 * p) * q := Nat.mul_le_mul_right q (by omega)
    have h4 : 2 * (3 * ((3 * p + 1) * q / 2)) = (9 * p + 3) * q := by
      have : 2 * (3 * ((3 * p + 1) * q / 2)) = 3 * (2 * ((3 * p + 1) * q / 2)) := by omega
      rw [this, h2f, ← Nat.mul_assoc]
      congr 1; omega
    have h5 : 10 * (p * q) = (10 * p) * q := (Nat.mul_assoc 10 p q).symm
    clear_value N kmin; clear * - h2 h3 h4 h5 hkmin_def h4d1; omega
  have hdisj := singleton_mid_gap_disjoint hbound h0 hno hd1 hfree1 honly hover1 hover2
  let Aq := A.filter (fun z => z % q = q - 1)
  have hsub : Aq ⊆ ((iccNat 0 ((p - 3) / 2) ∪ iccNat p ((3 * p - 3) / 2)).image
      (fun k => k * q + (q - 1))) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hzN := hbound z hz.1
    set k := z / q
    have hzeq : z = k * q + (q - 1) := by
      have hd := Nat.div_add_mod z q; rw [Nat.mul_comm q k, hz.2] at hd; exact hd.symm
    clear_value k N kmin
    have hkmax : k ≤ (3 * p - 3) / 2 := by
      by_contra hgt
      have hmul := Nat.mul_le_mul_right q
        (show (3 * p - 1) / 2 ≤ k by clear * - hgt hp3 hodd_p; omega)
      have hf2 : 2 * (((3 * p - 1) / 2) * q + q) = (3 * p + 1) * q := by
        rw [show ((3 * p - 1) / 2) * q + q = ((3 * p - 1) / 2 + 1) * q by
          rw [Nat.add_mul, one_mul], ← Nat.mul_assoc]
        congr 1; clear * - hp3 hodd_p; omega
      clear * - hzN hzeq hmul hf2 hN_lin hp3 hpq; omega
    refine Finset.mem_image.2 ⟨k, Finset.mem_union.2 ?_, hzeq.symm⟩
    by_cases hklo : k ≤ (p - 3) / 2
    · exact Or.inl (mem_iccNat.2 ⟨Nat.zero_le _, hklo⟩)
    · by_cases hkhi : p ≤ k
      · exact Or.inr (mem_iccNat.2 ⟨hkhi, hkmax⟩)
      · exfalso
        have hm1 := Nat.mul_le_mul_right q
          (show (p - 1) / 2 ≤ k by clear * - hklo hp3 hodd_p; omega)
        have hm2 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hkhi))
        rw [Nat.succ_mul] at hm2
        have hh2 : 2 * (((p - 1) / 2) * q + q) = (p + 1) * q := by
          rw [show ((p - 1) / 2) * q + q = ((p - 1) / 2 + 1) * q by rw [Nat.add_mul, one_mul],
            ← Nat.mul_assoc]
          congr 1; clear * - hp3 hodd_p; omega
        exact hdisj z hz.1 (by clear * - hzeq hm1 hh2 hN_lin hp3 hpq; omega)
          (by clear * - hzeq hm2 hN_lin hp3 hpq; omega)
  have hcard_Aq : Aq.card = p := hmodq (q - 1) (Nat.sub_lt hq.pos Nat.one_pos)
  have hcard_rhs : (((iccNat 0 ((p - 3) / 2) ∪ iccNat p ((3 * p - 3) / 2)).image
      (fun k => k * q + (q - 1)))).card ≤ p - 1 :=
    Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      (by rw [card_iccNat, card_iccNat]; clear * - hp3 hodd_p; omega))
  have hcl := (Finset.card_le_card hsub).trans hcard_rhs
  rw [hcard_Aq] at hcl; clear * - hcl hp3; omega

/-! ### Section 4: `N(3, q) = 5q - 2` and the master two-block counterexample engine -/

/-- Upper bound for `p = 3` and any prime `q ≥ 5`: `A = [0, q - 1] ∪ [2q, 3q - 1] ∪ [4q, 5q - 1]`
is admissible on `[0, 5q - 1]` and fails `HasUniqueOverlapPoint`. -/
private lemma three_prime_upper {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∃ A : Finset ℕ, IsUniformPrimeSet 3 q (5 * q - 1) A ∧ ¬ HasUniqueOverlapPoint A := by
  let B₀ := iccNat 0 (q - 1)
  let B₁ := iccNat (2 * q) (3 * q - 1)
  let B₂ := iccNat (4 * q) (5 * q - 1)
  let A := B₀ ∪ B₁ ∪ B₂
  have hmemA : ∀ x : ℕ, x ∈ A ↔
      x < q ∨ (2 * q ≤ x ∧ x < 3 * q) ∨ (4 * q ≤ x ∧ x < 5 * q) := by
    intro x
    simp only [A, B₀, B₁, B₂, Finset.mem_union, mem_iccNat]
    omega
  have hd01 : Disjoint B₀ B₁ := Finset.disjoint_left.2 (fun x h0 h1 => by
    rw [mem_iccNat] at h0 h1; omega)
  have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.2 (fun x h01 h2 => by
    rw [mem_iccNat] at h2
    rcases Finset.mem_union.1 h01 with h0 | h1
    · rw [mem_iccNat] at h0; omega
    · rw [mem_iccNat] at h1; omega)
  have hcard : A.card = 3 * q := by
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      card_iccNat, card_iccNat, card_iccNat]
    omega
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have : q % 3 ≠ 0 := fun h => by
      have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases hq.eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega
    omega
  have hadm : IsUniformPrimeSet 3 q (5 * q - 1) A := by
    refine ⟨fun a ha => by rw [hmemA] at ha; omega, (hmemA 0).2 (Or.inl hq.pos), hcard, ?_, ?_⟩
    · intro r hr
      have hbij : (A.filter (fun a => a % 3 = r)).card =
          (B₀.filter (fun a => a % 3 = r)).card +
          (B₀.filter (fun a => (a + 2 * q) % 3 = r)).card +
          (B₀.filter (fun a => (a + 4 * q) % 3 = r)).card := by
        have h1 : (B₁.filter (fun a => a % 3 = r)).card =
            (B₀.filter (fun a => (a + 2 * q) % 3 = r)).card := by
          have himg : B₁.filter (fun a => a % 3 = r) =
              (B₀.filter (fun a => (a + 2 * q) % 3 = r)).image (fun a => a + 2 * q) := by
            ext x; simp only [B₀, B₁, Finset.mem_filter, mem_iccNat, Finset.mem_image]
            exact ⟨fun hx => ⟨x - 2 * q, ⟨by omega, by
              have : x - 2 * q + 2 * q = x := by omega
              rw [this]; exact hx.2⟩, by omega⟩,
              fun ⟨a, ha, hax⟩ => by subst hax; exact ⟨by omega, ha.2⟩⟩
          rw [himg, Finset.card_image_of_injective _ (add_left_injective _)]
        have h2 : (B₂.filter (fun a => a % 3 = r)).card =
            (B₀.filter (fun a => (a + 4 * q) % 3 = r)).card := by
          have himg : B₂.filter (fun a => a % 3 = r) =
              (B₀.filter (fun a => (a + 4 * q) % 3 = r)).image (fun a => a + 4 * q) := by
            ext x; simp only [B₀, B₂, Finset.mem_filter, mem_iccNat, Finset.mem_image]
            exact ⟨fun hx => ⟨x - 4 * q, ⟨by omega, by
              have : x - 4 * q + 4 * q = x := by omega
              rw [this]; exact hx.2⟩, by omega⟩,
              fun ⟨a, ha, hax⟩ => by subst hax; exact ⟨by omega, ha.2⟩⟩
          rw [himg, Finset.card_image_of_injective _ (add_left_injective _)]
        change ((B₀ ∪ B₁ ∪ B₂).filter (fun a => a % 3 = r)).card = _
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hd012), Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd01), h1, h2]
      rw [hbij]
      let F₀ := B₀.filter (fun a => a % 3 = r)
      let F₁ := B₀.filter (fun a => (a + 2 * q) % 3 = r)
      let F₂ := B₀.filter (fun a => (a + 4 * q) % 3 = r)
      have hf01 : Disjoint F₀ F₁ :=
        Finset.disjoint_filter.2 (fun a _ h0 h1 => by clear * - h0 h1 hq3; omega)
      have hf012 : Disjoint (F₀ ∪ F₁) F₂ := Finset.disjoint_left.2 (fun a h01 h2 => by
        have m2 := (Finset.mem_filter.1 h2).2
        rcases Finset.mem_union.1 h01 with h0 | h1
        · have m0 := (Finset.mem_filter.1 h0).2; clear * - m0 m2 hq3; omega
        · have m1 := (Finset.mem_filter.1 h1).2; clear * - m1 m2 hq3; omega)
      have hfall : F₀ ∪ F₁ ∪ F₂ = B₀ := by
        ext a; simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim (fun h' => h'.elim And.left And.left) And.left,
          fun ha => by simp only [ha, true_and]; clear * - hr hq3; omega⟩
      change F₀.card + F₁.card + F₂.card = q
      rw [← Finset.card_union_of_disjoint hf01, ← Finset.card_union_of_disjoint hf012,
        hfall, card_iccNat]
      omega
    · intro r hr
      have heq : A.filter (fun a => a % q = r) = {r, 2 * q + r, 4 * q + r} := by
        ext x
        simp only [Finset.mem_filter, hmemA, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hxm⟩
          have hxd := Nat.div_add_mod x q
          generalize x / q = qx at hxd
          have hqx : qx ≤ 4 := by
            by_contra hgt
            have := Nat.mul_le_mul_left q (show 5 ≤ qx by omega)
            omega
          rcases (show qx = 0 ∨ qx = 1 ∨ qx = 2 ∨ qx = 3 ∨ qx = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl <;> omega
        · rintro (rfl | rfl | rfl)
          · exact ⟨by omega, Nat.mod_eq_of_lt hr⟩
          · refine ⟨by omega, ?_⟩
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
          · refine ⟨by omega, ?_⟩
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      rw [heq, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hdiff : ∀ z : ℤ, inDiff A z ↔ z.natAbs ≠ q ∧ z.natAbs ≠ 3 * q ∧ z.natAbs < 5 * q := by
    intro z
    rw [inDiff_nat_abs]
    set u := z.natAbs with hs_19
    constructor
    · rintro ⟨b, hb, c, hc, hbc⟩
      rw [hmemA] at hb hc; clear_value u; clear * - hb hc hbc; omega
    · rintro ⟨h1, h2, h3⟩
      have h0A : 0 ∈ A := hadm.2.1
      clear_value u
      by_cases hu1 : u < q
      · exact ⟨u, (hmemA _).2 (Or.inl hu1), 0, h0A, rfl⟩
      · by_cases hu2 : u ≤ 2 * q
        · exact ⟨2 * q, (hmemA _).2 (Or.inr (Or.inl ⟨le_rfl, by clear * - hq5; omega⟩)),
            2 * q - u, (hmemA _).2 (Or.inl (by clear * - h1 hu1 hu2; omega)),
            by clear * - hu2; omega⟩
        · by_cases hu3 : u < 3 * q
          · exact ⟨u, (hmemA _).2 (Or.inr (Or.inl ⟨by clear * - hu2; omega, hu3⟩)), 0, h0A, rfl⟩
          · by_cases hu4 : u ≤ 4 * q
            · exact ⟨4 * q, (hmemA _).2 (Or.inr (Or.inr ⟨le_rfl, by clear * - hq5; omega⟩)),
                4 * q - u, (hmemA _).2 (Or.inl (by clear * - h2 hu3 hu4; omega)),
                by clear * - hu4; omega⟩
            · exact ⟨u, (hmemA _).2 (Or.inr (Or.inr ⟨by clear * - hu4; omega, h3⟩)), 0, h0A, rfl⟩
  refine ⟨A, hadm, not_hasUniqueOverlapPoint_of_no_singleton (by omega) (fun x => ?_)⟩
  have hn : ∀ a : ℕ, ¬ ((x - (a : ℤ)).natAbs ≠ q ∧ (x - (a : ℤ)).natAbs ≠ 3 * q ∧
      (x - (a : ℤ)).natAbs < 5 * q) → ¬ inDiff A (x - (a : ℤ)) :=
    fun a h hD => h ((hdiff _).1 hD)
  have hp2 : ∀ a b : ℕ, a < b → a ∈ A → b ∈ A →
      ((x - (a : ℤ)).natAbs = q ∨ (x - (a : ℤ)).natAbs = 3 * q ∨ 5 * q ≤ (x - (a : ℤ)).natAbs) →
      ((x - (b : ℤ)).natAbs = q ∨ (x - (b : ℤ)).natAbs = 3 * q ∨ 5 * q ≤ (x - (b : ℤ)).natAbs) →
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ ¬ inDiff A (x - (a₁ : ℤ)) ∧ ¬ inDiff A (x - (a₂ : ℤ)) :=
    fun a b hlt ha hb h1 h2 => ⟨a, ha, b, hb, Nat.ne_of_lt hlt,
      hn a (fun g => h1.elim g.1 (fun h => h.elim g.2.1 (fun e => Nat.not_lt_of_ge e g.2.2))),
      hn b (fun g => h2.elim g.1 (fun h => h.elim g.2.1 (fun e => Nat.not_lt_of_ge e g.2.2)))⟩
  have hqpos : 0 < q := lt_of_lt_of_le (leRfl rfl) hq5
  have hL : ∀ r < q, r ∈ A := fun r hr => (hmemA r).2 (Or.inl hr)
  have hM : ∀ r < q, r + 2 * q ∈ A := fun r hr =>
    (hmemA _).2 (Or.inr (Or.inl ⟨Nat.le_add_left _ _, by omega⟩))
  have h2qpos : 0 < 2 * q := Nat.mul_pos (leRfl rfl) hqpos
  by_cases hx1 : x ≤ -2
  · have h5 : 5 * q - 2 < 5 * q - 1 := by omega
    have h5lt : 5 * q - 1 < 5 * q := Nat.sub_lt (Nat.mul_pos (leRfl rfl) hqpos) Nat.one_pos
    have h4le : 4 * q ≤ 5 * q - 2 := by omega
    exact Or.inr (hp2 (5 * q - 2) (5 * q - 1) h5
      ((hmemA _).2 (Or.inr (Or.inr ⟨h4le, lt_trans h5 h5lt⟩)))
      ((hmemA _).2 (Or.inr (Or.inr ⟨Nat.le_of_lt (lt_of_le_of_lt h4le h5), h5lt⟩)))
      (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega))))
  · by_cases hx2 : x = -1
    · have hq1 : q - 1 < q := Nat.sub_lt hqpos Nat.one_pos
      exact Or.inr (hp2 (q - 1) (q - 1 + 2 * q) (Nat.lt_add_of_pos_right h2qpos)
        (hL _ hq1) (hM _ hq1) (Or.inl (by omega)) (Or.inr (Or.inl (by omega))))
    · by_cases hx3 : x < (q : ℤ)
      · exact Or.inl (fun a ha =>
          (hdiff _).2 (by rw [hmemA] at ha; clear * - hx1 hx2 hx3 ha; omega))
      · by_cases hx4 : x < (2 * q : ℤ)
        · set r : ℕ := (x - (q : ℤ)).toNat with hr_def
          have hr : r < q ∧ x = (r : ℤ) + (q : ℤ) := by clear * - hr_def hx3 hx4; omega
          clear_value r
          exact Or.inr (hp2 r (r + 2 * q) (Nat.lt_add_of_pos_right h2qpos)
            (hL r hr.1) (hM r hr.1) (Or.inl (by clear * - hr; omega))
            (Or.inl (by clear * - hr; omega)))
        · by_cases hx5 : x < (3 * q : ℤ)
          · exact Or.inl (fun a ha =>
              (hdiff _).2 (by rw [hmemA] at ha; clear * - hx4 hx5 ha; omega))
          · by_cases hx6 : x < (4 * q : ℤ)
            · set r : ℕ := (x - (3 * q : ℤ)).toNat with hr_def
              have hr : r < q ∧ x = (r : ℤ) + 3 * (q : ℤ) := by clear * - hr_def hx5 hx6; omega
              clear_value r
              exact Or.inr (hp2 r (r + 2 * q) (Nat.lt_add_of_pos_right h2qpos)
                (hL r hr.1) (hM r hr.1) (Or.inr (Or.inl (by clear * - hr; omega)))
                (Or.inl (by clear * - hr; omega)))
            · by_cases hx7 : x < (5 * q : ℤ)
              · exact Or.inl (fun a ha =>
                  (hdiff _).2 (by rw [hmemA] at ha; clear * - hx6 hx7 ha; omega))
              · by_cases hx8 : x = (5 * q : ℤ)
                · exact Or.inr (hp2 0 (0 + 2 * q) (Nat.lt_add_of_pos_right h2qpos)
                    (hL 0 hqpos) (hM 0 hqpos)
                    (Or.inr (Or.inr (by omega))) (Or.inr (Or.inl (by omega))))
                · exact Or.inr (hp2 0 1 Nat.one_pos (hL 0 hqpos)
                    (hL 1 (lt_of_lt_of_le (leRfl rfl) hq5))
                    (Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega))))

/-- Exact interval threshold for `p = 3` and every prime `q ≥ 5`: `N(3, q) = 5 * q - 2`. -/
theorem three_prime_exact {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet 3 q N A → HasUniqueOverlapPoint A}
      (5 * q - 2) := by
  have heq : (3 * 3 + 1) * q / 2 - 2 = 5 * q - 2 := by omega
  refine ⟨fun A hA => hasUniqueOverlapPoint_of_nat
    (odd_prime_universal_lower Nat.prime_three hq le_rfl (by omega) (heq.symm ▸ hA)), ?_⟩
  intro N hN
  by_contra hgt
  rcases three_prime_upper hq hq5 with ⟨A, hadm, hnot⟩
  exact hnot (hN A (isUniformPrimeSet_mono (by omega) hadm))

/-- Master two-block non-overlap theorem: for any `d ≥ 4`, `g ≥ 1`, `M_R = 2 * d + g`,
`N = M_R + d - 1`, and any hole set `H ⊆ {2, ..., d - 2}`, the punctured two-block set
`A = ([0, d - 1] \ H) ∪ [M_R, N]` has exact difference set
`{z : |z| ≤ d - 1 ∨ (d + g + 1 ≤ |z| ∧ |z| ≤ N)}` and fails `HasUniqueOverlapPoint`. -/
private lemma two_block_not_hasUniqueOverlapPoint {d g : ℕ} (hd : 4 ≤ d) (hg : 1 ≤ g)
    {H : Finset ℕ} (hH : ∀ h ∈ H, 2 ≤ h ∧ h ≤ d - 2) :
    ¬ HasUniqueOverlapPoint ((iccNat 0 (d - 1) \ H) ∪ iccNat (2 * d + g) (3 * d + g - 1)) := by
  set MR := 2 * d + g with hs_20
  set N := 3 * d + g - 1 with hs_21
  set A := (iccNat 0 (d - 1) \ H) ∪ iccNat MR N
  have hL : ∀ a : ℕ, a ≤ d - 1 → a ∉ H → a ∈ A := fun a ha hn =>
    Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨mem_iccNat.2 ⟨Nat.zero_le _, ha⟩, hn⟩)
  have hR : ∀ a : ℕ, MR ≤ a → a ≤ N → a ∈ A := fun a h1 h2 =>
    Finset.mem_union_right _ (mem_iccNat.2 ⟨h1, h2⟩)
  have h0 : 0 ∈ A := hL 0 (by omega) (fun h => by have := hH 0 h; omega)
  have h1 : 1 ∈ A := hL 1 (by omega) (fun h => by have := hH 1 h; omega)
  have hd1 : d - 1 ∈ A := hL (d - 1) le_rfl (fun h => by have := hH (d - 1) h; omega)
  have hmemA : ∀ a ∈ A, a ≤ d - 1 ∨ (MR ≤ a ∧ a ≤ N) := by
    intro a ha
    rcases Finset.mem_union.1 ha with hl | hr
    · exact Or.inl (mem_iccNat.1 (Finset.mem_sdiff.1 hl).1).2
    · exact Or.inr (mem_iccNat.1 hr)
  have hcard2 : 2 ≤ A.card := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h1
    exact (by simp : ({0, 1} : Finset ℕ).card = 2) ▸ Finset.card_le_card hsub
  have hdiff : ∀ z : ℤ, inDiff A z ↔
      z.natAbs ≤ d - 1 ∨ (d + g + 1 ≤ z.natAbs ∧ z.natAbs ≤ N) := by
    intro z
    rw [inDiff_nat_abs]
    set u := z.natAbs with hs_22
    constructor
    · rintro ⟨b, hb, c, hc, hbc⟩
      have hb' := hmemA b hb
      have hc' := hmemA c hc
      omega
    · rintro (hu | ⟨hu1, hu2⟩)
      · exact ⟨MR + u, hR _ (by omega) (by omega), MR, hR _ le_rfl (by omega), by omega⟩
      · by_cases huMR : u ≤ MR
        · exact ⟨u + (d - 1), hR _ (by omega) (by omega), d - 1, hd1, by omega⟩
        · exact ⟨u, hR _ (by omega) hu2, 0, h0, by omega⟩
  apply not_hasUniqueOverlapPoint_of_no_singleton hcard2
  intro x
  have hn : ∀ a : ℕ, ¬ ((x - (a : ℤ)).natAbs ≤ d - 1 ∨
      (d + g + 1 ≤ (x - (a : ℤ)).natAbs ∧ (x - (a : ℤ)).natAbs ≤ N)) →
      ¬ inDiff A (x - (a : ℤ)) := fun a h hD => h ((hdiff _).1 hD)
  have hMR : MR ∈ A := hR MR le_rfl (by omega)
  have hN : N ∈ A := hR N (by omega) le_rfl
  have hdN : d - 1 < N := by omega
  have hMRpos : 0 < MR := by omega
  by_cases hx1 : x ≤ -2
  · exact Or.inr ⟨N - 1, hR _ (by omega) (Nat.sub_le _ _), N, hN,
      Nat.ne_of_lt (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hdN) Nat.one_pos),
      hn _ (by omega), hn _ (by omega)⟩
  · clear_value MR N A
    by_cases hx2 : x = -1
    · exact Or.inr ⟨d - 1, hd1, N, hN, Nat.ne_of_lt hdN,
        hn _ (by clear * - hx2 hd hg hs_21; omega), hn _ (by clear * - hx2 hd hg hs_21; omega)⟩
    · by_cases hx3 : x ≤ (d - 1 : ℕ)
      · exact Or.inl (fun a ha => (hdiff _).2
          (by have hm := hmemA a ha; clear * - hm hx1 hx2 hx3 hd hg hs_20 hs_21; omega))
      · by_cases hx4 : x = (d : ℤ)
        · exact Or.inr ⟨0, h0, MR, hMR, Nat.ne_of_lt hMRpos,
            hn _ (by clear * - hx4 hd hg; omega), hn _ (by clear * - hx4 hd hg hs_20 hs_21; omega)⟩
        · by_cases hx5 : x ≤ (MR - 2 : ℕ)
          · set b₀ : ℕ := max MR (x + (d : ℤ)).toNat with hb0_def
            have hb₀ : MR ≤ b₀ ∧ b₀ + 1 ≤ N := by
              clear * - hb0_def hx3 hx4 hx5 hd hg hs_20 hs_21; omega
            exact Or.inr ⟨b₀, hR _ hb₀.1 (Nat.le_of_succ_le hb₀.2), b₀ + 1,
              hR _ (Nat.le_succ_of_le hb₀.1) hb₀.2, Nat.ne_of_lt (Nat.lt_succ_self _),
              hn _ (by clear_value b₀; clear * - hb0_def hx3 hx4 hx5 hd hg hs_20 hs_21; omega),
              hn _ (by clear_value b₀; clear * - hb0_def hx3 hx4 hx5 hd hg hs_20 hs_21; omega)⟩
          · by_cases hx6 : x = (MR - 1 : ℕ)
            · exact Or.inr ⟨d - 1, hd1, N, hN, Nat.ne_of_lt hdN,
                hn _ (by clear * - hx6 hd hg hs_20 hs_21; omega),
                hn _ (by clear * - hx6 hd hg hs_20 hs_21; omega)⟩
            · by_cases hx7 : x ≤ (N : ℤ)
              · exact Or.inl (fun a ha => (hdiff _).2
                  (by have hm := hmemA a ha; clear * - hm hx5 hx6 hx7 hd hg hs_20 hs_21; omega))
              · by_cases hx8 : x = (N + 1 : ℤ)
                · exact Or.inr ⟨0, h0, MR, hMR, Nat.ne_of_lt hMRpos,
                    hn _ (by clear * - hx8 hd hg hs_21; omega),
                    hn _ (by clear * - hx8 hd hg hs_20 hs_21; omega)⟩
                · exact Or.inr ⟨0, h0, 1, h1, nofun,
                    hn _ (by clear * - hx7 hx8 hd hg hs_21; omega),
                    hn _ (by clear * - hx7 hx8 hd hg hs_21; omega)⟩

/-- Residue count in a contiguous interval of length `d`: for `m > 0` and `r < m`,
`((iccNat a (a + d - 1)).filter (· % m = r)).card = d / m + 1_{(r + m - a % m) % m < d % m}`. -/
private lemma card_filter_mod_range (m d r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((Finset.range d).filter (fun x => x % m = r)).card =
      d / m + if r < d % m then 1 else 0 := by
  set cnt := d / m + if r < d % m then 1 else 0 with hs_23
  have heq : (Finset.range d).filter (fun x => x % m = r) =
      (Finset.range cnt).image (fun k => k * m + r) := by
    ext x
    simp only [cnt, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxd, hxr⟩
      refine ⟨x / m, ?_, by have := Nat.div_add_mod x m; rw [Nat.mul_comm] at this; omega⟩
      have hdm := Nat.div_add_mod d m
      have hxm := Nat.div_add_mod x m
      have hd_lt : d % m < m := Nat.mod_lt d hm
      have hx_lt : x % m < m := Nat.mod_lt x hm
      split_ifs with hlt
      · by_contra hge
        have : (d / m + 1) * m ≤ (x / m) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, one_mul, Nat.mul_comm (d / m) m, Nat.mul_comm (x / m) m] at this
        omega
      · by_contra hge
        have : (d / m) * m ≤ (x / m) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.mul_comm (d / m) m, Nat.mul_comm (x / m) m] at this
        omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ?_⟩
      · have hdm := Nat.div_add_mod d m
        split_ifs at hk with hlt
        · have : k * m ≤ (d / m) * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.mul_comm (d / m) m] at this; omega
        · have : (k + 1) * m ≤ (d / m) * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul, one_mul, Nat.mul_comm (d / m) m] at this; omega
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
    have : k₁ * m = k₂ * m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm this), Finset.card_range]

private lemma card_filter_mod_icc (a d m r : ℕ) (hd : 0 < d) (hm : 0 < m) (hr : r < m) :
    ((iccNat a (a + d - 1)).filter (fun x => x % m = r)).card =
      d / m + if (r + m - a % m) % m < d % m then 1 else 0 := by
  set r' := (r + m - a % m) % m with hs_24
  have hr' : r' < m := Nat.mod_lt _ hm
  have himg : (iccNat a (a + d - 1)).filter (fun x => x % m = r) =
      ((Finset.range d).filter (fun k => k % m = r')).image (fun k => a + k) := by
    ext x
    simp only [Finset.mem_filter, mem_iccNat, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hxm⟩
      refine ⟨x - a, ⟨by omega, ?_⟩, by omega⟩
      have hadd : (a % m + (x - a) % m) % m = r := by
        rw [← Nat.add_mod, show a + (x - a) = x by omega, hxm]
      have ham : a % m < m := Nat.mod_lt a hm
      have hkm : (x - a) % m < m := Nat.mod_lt (x - a) hm
      generalize a % m = am at hadd ham hs_24
      generalize (x - a) % m = km at hadd hkm ⊢
      clear_value r'; clear * - hadd ham hkm hr hs_24
      by_cases hle : am ≤ r
      · rw [hs_24, show r + m - am = (r - am) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : am + km < m
        · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
      · rw [hs_24, Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : am + km < m
        · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
    · rintro ⟨k, ⟨hkd, hkm⟩, rfl⟩
      refine ⟨(by omega), ?_⟩
      rw [Nat.add_mod, hkm]
      have ham : a % m < m := Nat.mod_lt a hm
      by_cases hle : a % m ≤ r
      · have : r' = r - a % m := by
          have : r + m - a % m = (r - a % m) + m := by omega
          simp only [r', this, Nat.add_mod_right, Nat.mod_eq_of_lt (show r - a % m < m by omega)]
        rw [this, show a % m + (r - a % m) = r by omega, Nat.mod_eq_of_lt hr]
      · have : r' = r + m - a % m := Nat.mod_eq_of_lt (by omega)
        rw [this, show a % m + (r + m - a % m) = r + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [himg, Finset.card_image_of_injective _ (add_right_injective a),
    card_filter_mod_range m d r' hm hr']

/-- Residue-class count of a punctured two-block set `([0, d - 1] \ H) ∪ [MR, N]` modulo `m`. -/
private lemma two_block_mod_count {d MR N m qm rm mm r : ℕ} {H E : Finset ℕ}
    (hd : 0 < d) (hm : 0 < m) (hr : r < m) (hN : MR + d - 1 = N)
    (hsubH : H ⊆ iccNat 0 (d - 1))
    (hdisj : Disjoint (iccNat 0 (d - 1) \ H) (iccNat MR N))
    (hdm : d / m = qm ∧ d % m = rm) (hMR : MR % m = mm)
    (hcHE : H.card = E.card) (hH_mem : ∀ h ∈ H, h % m ∈ E)
    (hH_inj : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ % m = h₂ % m → h₁ = h₂) :
    (((iccNat 0 (d - 1) \ H) ∪ iccNat MR N).filter (fun x => x % m = r)).card =
      (qm + if r < rm then 1 else 0) - (if r ∈ E then 1 else 0) +
        (qm + if (r + m - mm) % m < rm then 1 else 0) := by
  have hL := card_filter_mod_icc 0 d m r hd hm hr
  simp only [zero_add, Nat.zero_mod, Nat.sub_zero, hdm.1, hdm.2,
    show (r + m) % m = r by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]] at hL
  have hR := card_filter_mod_icc MR d m r hd hm hr
  rw [hN, hdm.1, hdm.2, hMR] at hR
  have himg : H.image (fun h => h % m) = E :=
    Finset.eq_of_subset_of_card_le
      (fun j hj => by rcases Finset.mem_image.1 hj with ⟨h, hh, rfl⟩; exact hH_mem h hh)
      (by rw [Finset.card_image_of_injOn (fun x hx y hy h => hH_inj x hx y hy h), hcHE])
  have hH : (H.filter (fun x => x % m = r)).card = if r ∈ E then 1 else 0 := by
    by_cases hre : r ∈ E
    · have hmem : r ∈ H.image (fun h => h % m) := himg.symm ▸ hre
      rcases Finset.mem_image.1 hmem with ⟨h₀, hh₀, hm₀⟩
      rw [if_pos hre, Finset.card_eq_one]
      refine ⟨h₀, ?_⟩
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxm⟩ => hH_inj x hx h₀ hh₀ (hxm.trans hm₀.symm), fun hx => hx ▸ ⟨hh₀, hm₀⟩⟩
    · rw [if_neg hre, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h hh hm'; exact hre (hm' ▸ hH_mem h hh)
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hsdiff : (iccNat 0 (d - 1) \ H).filter (fun x => x % m = r) =
      ((iccNat 0 (d - 1)).filter (fun x => x % m = r)) \ (H.filter (fun x => x % m = r)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; exact
      ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, fun h => b h.1⟩,
        fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, fun h => b ⟨h, c⟩⟩, c⟩⟩
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsubH), hL, hR, hH]

private lemma div_mod_of_eq {d m qm rm : ℕ} (hm : 0 < m) (hrm : rm < m) (heq : d = qm * m + rm) :
    d / m = qm ∧ d % m = rm :=
  ⟨by rw [heq, Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hrm, add_zero],
    by rw [heq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrm]⟩

/-- Division and remainder of `d = (u * v + s) / 2` modulo `v` for odd `u, v` and odd `s < v`. -/
private lemma odd_div_mod_half {u v s d : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (hs : s < v)
    (hodd_s : s % 2 = 1) (h2d : 2 * d = u * v + s) :
    d / v = (u - 1) / 2 ∧ d % v = (v + s) / 2 := by
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (fun e => absurd (e ▸ hu) nofun)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (fun e => absurd (e ▸ hv) nofun)
  have h1 : 2 * (((u - 1) / 2) * v) + v = u * v := by
    rw [← Nat.mul_assoc, odd_two_mul_pred_div hu,
      show (u - 1) * v + v = (u - 1 + 1) * v by rw [Nat.add_mul, one_mul],
      Nat.sub_add_cancel hu1]
  have hvs : 2 * ((v + s) / 2) = v + s :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hv, hodd_s]))
  exact div_mod_of_eq hv0 (by omega) (by omega)

/-- Unified cyclic-interval residue count for a punctured two-block set `([0, d - 1] \ H) ∪ [MR, N]`
when `d % m = b`, `MR % m = a`, `a + b = m + c`, and `H mod m = [0, c) ∪ [a, b)`. -/
private lemma two_block_cyclic_mod {d MR N m a b c qm : ℕ} {H : Finset ℕ}
    (hd : 1 ≤ d) (hN : N = MR + d - 1) (hsubH : H ⊆ iccNat 0 (d - 1))
    (hdisj : Disjoint (iccNat 0 (d - 1) \ H) (iccNat MR N))
    (hdm : d / m = qm ∧ d % m = b) (hMRm : MR % m = a)
    (hc : c ≤ a) (ha : a ≤ b) (hb : b ≤ m) (ham : a < m) (hab : a + b = m + c)
    (hcard : H.card = c + (b - a))
    (hmod : ∀ h ∈ H, h % m < c ∨ (a ≤ h % m ∧ h % m < b))
    (hinj : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ % m = h₂ % m → h₁ = h₂) :
    ∀ r < m,
      (((iccNat 0 (d - 1) \ H) ∪ iccNat MR N).filter (fun x => x % m = r)).card = 2 * qm + 1 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le a) ham
  let E : Finset ℕ := (Finset.range c) ∪ iccNat a (b - 1)
  have hmemE : ∀ i : ℕ, i ∈ E ↔ i < c ∨ (a ≤ i ∧ i < b) := by
    intro i; simp only [E, Finset.mem_union, Finset.mem_range, mem_iccNat]
    exact or_congr Iff.rfl ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, Nat.le_sub_one_of_lt h.2⟩⟩
  have hcE : H.card = E.card := by
    rw [hcard, Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun x h1 h2 =>
      Nat.not_le_of_gt (lt_of_lt_of_le (Finset.mem_range.1 h1) hc) (mem_iccNat.1 h2).1)),
      Finset.card_range, card_iccNat]
    by_cases hlt : a < b
    · rw [Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le a) hlt)]
    · have heq : a = b := Nat.le_antisymm ha (Nat.le_of_not_lt hlt)
      subst heq; omega
  intro r hr
  rw [two_block_mod_count hd hm hr hN.symm hsubH hdisj hdm hMRm hcE
    (fun h hh => (hmemE _).2 (hmod h hh)) hinj, if_congr (hmemE r) rfl rfl]
  by_cases hge : a ≤ r
  · have hrm : (r + m - a) % m = r - a := by
      rw [show r + m - a = (r - a) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le r a) hr)]
    have h2 : r - a < b := by omega
    have hnc : ¬ r < c := Nat.not_lt_of_ge (le_trans hc hge)
    by_cases hrb : r < b
    · rw [hrm, if_pos hrb, if_pos (Or.inr ⟨hge, hrb⟩), if_pos h2, Nat.add_sub_cancel,
        Nat.two_mul, Nat.add_assoc]
    · rw [hrm, if_neg hrb, if_neg (fun g => g.elim hnc (fun g2 => hrb g2.2)), if_pos h2,
        add_zero, Nat.sub_zero, Nat.two_mul, Nat.add_assoc]
  · have hrb : r < b := lt_of_lt_of_le (Nat.lt_of_not_ge hge) ha
    have hrm : (r + m - a) % m = r + m - a := Nat.mod_eq_of_lt (by omega)
    by_cases hrc : r < c
    · rw [hrm, if_pos hrb, if_pos (Or.inl hrc), if_pos (show r + m - a < b by omega),
        Nat.add_sub_cancel, Nat.two_mul, Nat.add_assoc]
    · rw [hrm, if_pos hrb, if_neg (fun g => g.elim hrc (fun g2 => hge g2.1)),
        if_neg (show ¬ r + m - a < b by omega), Nat.sub_zero, add_zero,
        Nat.two_mul, Nat.add_right_comm qm 1 qm, Nat.add_assoc]

/-- Shared skeleton assembling `IsUniformPrimeSet p q N₀ A ∧ ¬ HasUniqueOverlapPoint A` from a
punctured two-block configuration `A = ([0, d - 1] \ H) ∪ [2d + g, 3d + g - 1]`. -/
private lemma two_block_assemble {p q s d g N₀ : ℕ} {H : Finset ℕ}
    (hd4 : 4 ≤ d) (hg1 : 1 ≤ g) (hN₀ : 3 * d + g - 1 = N₀) (hcard_eq : 2 * d - s = p * q)
    (hHr : ∀ h ∈ H, 2 ≤ h ∧ h ≤ d - 2) (hHc : H.card = s)
    (hmodp : ∀ r < p,
      (((iccNat 0 (d - 1) \ H) ∪ iccNat (2 * d + g) (3 * d + g - 1)).filter
        (fun x => x % p = r)).card = q)
    (hmodq : ∀ r < q,
      (((iccNat 0 (d - 1) \ H) ∪ iccNat (2 * d + g) (3 * d + g - 1)).filter
        (fun x => x % q = r)).card = p) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q N₀ A ∧ ¬ HasUniqueOverlapPoint A := by
  have hsubH : H ⊆ iccNat 0 (d - 1) := fun h hh =>
    mem_iccNat.2 ⟨Nat.zero_le _, le_trans (hHr h hh).2 (Nat.sub_le_sub_left (leRfl rfl) d)⟩
  have hdisj : Disjoint (iccNat 0 (d - 1) \ H) (iccNat (2 * d + g) (3 * d + g - 1)) :=
    Finset.disjoint_left.2 (fun x h1 h2 => by
      have a := (mem_iccNat.1 (Finset.mem_sdiff.1 h1).1).2
      have b := (mem_iccNat.1 h2).1; omega)
  refine ⟨(iccNat 0 (d - 1) \ H) ∪ iccNat (2 * d + g) (3 * d + g - 1),
    ⟨?_, ?_, ?_, hmodp, hmodq⟩, two_block_not_hasUniqueOverlapPoint hd4 hg1 hHr⟩
  · intro a ha; rw [← hN₀]
    rcases Finset.mem_union.1 ha with hl | hr
    · have := (mem_iccNat.1 (Finset.mem_sdiff.1 hl).1).2; omega
    · exact (mem_iccNat.1 hr).2
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.2
      ⟨mem_iccNat.2 ⟨le_rfl, Nat.zero_le _⟩, fun h0 => absurd (hHr 0 h0).1 nofun⟩)
  · have hsd : s ≤ d := by rw [← hHc]; exact (Finset.card_le_card hsubH).trans (by
      rw [card_iccNat]; omega)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsubH,
      card_iccNat, card_iccNat, hHc, ← hcard_eq]; omega

private lemma two_block_N_eq {p q s d g : ℕ} (hodd_p : p % 2 = 1)
    (h2d : 2 * d = p * q + s) (h2g : 2 * g + 3 * s = q) :
    3 * d + g = (3 * p + 1) * q / 2 ∧ 2 * d + g = p * q + (q - s) / 2 := by
  have h1 : (3 * p + 1) * q = 3 * (p * q) + q := by
    rw [← Nat.mul_assoc 3 p q, Nat.add_mul, one_mul]
  have h2 : ((3 * p + 1) * q) % 2 = 0 := by
    rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
  exact ⟨by omega, by omega⟩

private lemma generic_two_block_counterexample {p q s : ℕ}
    (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    {H : Finset ℕ} (hH_range : ∀ h ∈ H, 2 ≤ h ∧ h ≤ (p * q + s) / 2 - 2)
    (hH_card : H.card = s)
    (hH_modq : ∀ h ∈ H, (q - s) / 2 ≤ h % q ∧ h % q < (q + s) / 2)
    (hH_injq : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ % q = h₂ % q → h₁ = h₂)
    (hH_modp : ∀ h ∈ H, h % p < (q - p) / 2 ∨
      ((p - s) / 2 + (q - p) / 2 ≤ h % p ∧ h % p < (p + s) / 2))
    (hH_injp : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ % p = h₂ % p → h₁ = h₂) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hsp : s < p := by clear * - hq3p hs_hi; omega
  set d := (p * q + s) / 2
  set g := (q - 3 * s) / 2
  have h2d : 2 * d = p * q + s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
    (by rw [Nat.add_mod, Nat.mul_mod, hodd_p, hodd_q, hodd_s]))
  have hd_def : d = (p * q + s) / 2 := rfl
  have hg1 : 1 ≤ g ∧ 2 * g + 3 * s = q := by clear * - hodd_q hodd_s hs_hi; omega
  clear_value d g
  have hd4 : 4 ≤ d := by
    have h25 : 25 ≤ p * q := Nat.mul_le_mul hp5 (le_trans hp5 (Nat.le_of_lt hpq))
    clear * - h2d h25; omega
  rcases two_block_N_eq hodd_p h2d hg1.2 with ⟨hN, hMR⟩
  have hHr' : ∀ h ∈ H, 2 ≤ h ∧ h ≤ d - 2 := fun h hh => hd_def ▸ hH_range h hh
  clear hd_def hH_range
  have hsubH : H ⊆ iccNat 0 (d - 1) := fun h hh =>
    mem_iccNat.2 ⟨Nat.zero_le _, le_trans (hHr' h hh).2 (Nat.sub_le_sub_left (leRfl rfl) d)⟩
  have hdisj : Disjoint (iccNat 0 (d - 1) \ H) (iccNat (2 * d + g) (3 * d + g - 1)) :=
    Finset.disjoint_left.2 (fun x h1 h2 => by
      have a1 := (mem_iccNat.1 (Finset.mem_sdiff.1 h1).1).2
      have a2 := (mem_iccNat.1 h2).1
      clear * - a1 a2 hd4; omega)
  have hd1 : 1 ≤ d := le_trans (leRfl rfl) hd4
  have hN' : 3 * d + g - 1 = 2 * d + g + d - 1 := by
    rw [Nat.add_right_comm (2 * d) g d, show 2 * d + d = 3 * d by rw [← Nat.add_one_mul]]
  refine two_block_assemble hd4 hg1.1 (congrArg (· - 1) hN)
    (by clear * - h2d; omega) hHr' hH_card ?_ ?_
  · have hq_eq : 2 * ((q - 1) / 2) + 1 = q := by
      rw [odd_two_mul_pred_div hodd_q]; clear * - hp5 hpq; omega
    intro r hr; rw [← hq_eq]
    exact two_block_cyclic_mod hd1 hN' hsubH hdisj
      (odd_div_mod_half hodd_q hodd_p hsp hodd_s (by rwa [Nat.mul_comm p q] at h2d))
      (by rw [hMR, show (q - s) / 2 = (p - s) / 2 + (q - p) / 2 by
            clear * - hpq hsp hodd_p hodd_q hodd_s; omega]
          exact mod_eq_of_eq_add_mul (k := q) (by rw [Nat.mul_comm p q, Nat.add_comm])
            (by clear * - hpq hsp hs_lo hodd_p hodd_q hodd_s; omega))
      (Nat.le_add_left _ _)
      (by clear * - hpq hsp hs_lo hodd_p hodd_q hodd_s; omega)
      (by clear * - hsp; omega) (by clear * - hpq hsp hs_lo hodd_p hodd_q hodd_s; omega)
      (by clear * - hpq hsp hodd_p hodd_q hodd_s; omega)
      (by rw [hH_card]; clear * - hpq hsp hs_lo hodd_p hodd_q hodd_s; omega)
      hH_modp hH_injp r hr
  · have hp_eq : 2 * ((p - 1) / 2) + 1 = p := by
      rw [odd_two_mul_pred_div hodd_p, Nat.sub_add_cancel (le_trans (leRfl rfl) hp5)]
    intro r hr; rw [← hp_eq]
    exact two_block_cyclic_mod (a := (q - s) / 2) (b := (q + s) / 2) (c := 0) hd1 hN' hsubH hdisj
      (odd_div_mod_half hodd_p hodd_q (lt_trans hsp hpq) hodd_s h2d)
      (by rw [hMR]; exact mod_eq_of_eq_add_mul (k := p)
            (by rw [Nat.mul_comm p q, Nat.add_comm]) (by clear * - hpq hodd_s; omega))
      (Nat.zero_le _) (by clear * - hpq hsp hodd_s; omega) (by clear * - hpq hsp; omega)
      (by clear * - hpq hodd_s; omega) (by clear * - hpq hsp hodd_q hodd_s; omega)
      (by rw [hH_card]; clear * - hpq hsp hodd_q hodd_s; omega)
      (fun h hh => Or.inr (hH_modq h hh)) hH_injq r hr

/-- Sharp generic upper bound for `5 ≤ p < q` with `q ≥ 3 * p`: single contiguous hole interval
`H = [(q - p) / 2, (q + p) / 2 - 1]` of length `p` inside `L = [0, p(q + 1)/2 - 1]`. -/
private lemma large_ratio_upper {p q : ℕ} (hp5 : 5 ≤ p) (hq3p : 3 * p ≤ q)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hq_ne : q ≠ 3 * p) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hp0 : 0 < p := lt_of_lt_of_le (leRfl rfl) hp5
  have hq_ge : 3 * p + 2 ≤ q := by clear * - hq3p hodd_p hodd_q hq_ne; omega
  set d := ((q + 1) / 2) * p
  set g := (q - 3 * p) / 2
  have hdp : d / p = (q + 1) / 2 ∧ d % p = 0 :=
    ⟨Nat.mul_div_cancel _ hp0, Nat.mul_mod_left _ _⟩
  have h2d : 2 * d = p * q + p := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (odd_add_one_mod hodd_q)),
      Nat.mul_comm (q + 1) p, Nat.mul_add, Nat.mul_one]
  have hg1 : 1 ≤ g ∧ 2 * g + 3 * p = q := by clear * - hq_ge hodd_p hodd_q; omega
  clear_value d g
  have hd4 : 4 ≤ d := by
    have h25 : 25 ≤ p * q := Nat.mul_le_mul hp5 (show 5 ≤ q by clear * - hp5 hq_ge; omega)
    clear * - h2d h25; omega
  rcases two_block_N_eq hodd_p h2d hg1.2 with ⟨hN, hMR⟩
  let H := iccNat ((q - p) / 2) ((q + p) / 2 - 1)
  have hHr : ∀ h ∈ H, 2 ≤ h ∧ h ≤ d - 2 := fun h hh => by
    have a1 := mem_iccNat.1 hh; have a2 := Nat.mul_le_mul_right q hp5
    clear * - a1 a2 h2d hp5 hq_ge; omega
  have hHc : H.card = p := by rw [card_iccNat]; clear * - hp5 hq_ge hodd_p hodd_q; omega
  have hsubH : H ⊆ iccNat 0 (d - 1) := fun h hh =>
    mem_iccNat.2 ⟨Nat.zero_le _, le_trans (hHr h hh).2 (Nat.sub_le_sub_left (leRfl rfl) d)⟩
  have hdisj : Disjoint (iccNat 0 (d - 1) \ H) (iccNat (2 * d + g) (3 * d + g - 1)) :=
    Finset.disjoint_left.2 (fun x h1 h2 => by
      have a1 := (mem_iccNat.1 (Finset.mem_sdiff.1 h1).1).2
      have a2 := (mem_iccNat.1 h2).1
      clear * - a1 a2 hd4; omega)
  have hd1 : 1 ≤ d := le_trans (leRfl rfl) hd4
  have hN' : 3 * d + g - 1 = 2 * d + g + d - 1 := by
    rw [Nat.add_right_comm (2 * d) g d, show 2 * d + d = 3 * d by rw [← Nat.add_one_mul]]
  refine two_block_assemble hd4 hg1.1 (congrArg (· - 1) hN)
    (by clear * - h2d; omega) hHr hHc ?_ ?_
  · intro r hr
    have hL := card_filter_mod_icc 0 d p r hd1 hp0 hr
    have hR := card_filter_mod_icc (2 * d + g) d p r hd1 hp0 hr
    have hH := card_filter_mod_icc ((q - p) / 2) p p r (Nat.succ_le_of_lt hp0) hp0 hr
    simp only [zero_add, hdp.1, hdp.2, Nat.not_lt_zero, ↓reduceIte, add_zero, ← hN',
      show (q - p) / 2 + p - 1 = (q + p) / 2 - 1 by clear * - hq_ge hodd_p hodd_q; omega,
      Nat.div_self hp0, Nat.mod_self] at hL hR hH
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      show ((iccNat 0 (d - 1) \ H).filter (fun x => x % p = r)) =
        (iccNat 0 (d - 1)).filter (fun x => x % p = r) \ H.filter (fun x => x % p = r) from
        Finset.ext (fun x => by simp only [Finset.mem_filter, Finset.mem_sdiff]; exact
          ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, fun h => b h.1⟩,
           fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, fun h => b ⟨h, c⟩⟩, c⟩⟩),
      Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsubH), hL, hR, hH]
    clear * - hodd_q; omega
  · have hp_eq : 2 * ((p - 1) / 2) + 1 = p := by
      rw [odd_two_mul_pred_div hodd_p, Nat.sub_add_cancel (Nat.succ_le_of_lt hp0)]
    have hpq' : p < q := by clear * - hp5 hq_ge; omega
    have hqp_lt : (q + p) / 2 ≤ q := by clear * - hq_ge; omega
    intro r hr; rw [← hp_eq]
    exact two_block_cyclic_mod (a := (q - p) / 2) (b := (q + p) / 2) (c := 0) hd1 hN' hsubH hdisj
      (odd_div_mod_half hodd_p hodd_q hpq' hodd_p h2d)
      (by rw [hMR]; exact mod_eq_of_eq_add_mul (r := (q - p) / 2) (k := p)
            (Nat.add_comm _ _) (by clear * - hp5 hq_ge; omega))
      (Nat.zero_le _) (by clear * - hp5; omega) hqp_lt (by clear * - hp5 hq_ge; omega)
      (by clear * - hp5 hq_ge hodd_p hodd_q; omega)
      (by rw [hHc]; clear * - hp5 hq_ge hodd_p hodd_q; omega)
      (fun h hh => by
        have hx := mem_iccNat.1 hh
        rw [Nat.mod_eq_of_lt (show h < q by clear * - hx hqp_lt hp5; omega)]
        exact Or.inr ⟨hx.1, by clear * - hx hp5; omega⟩)
      (fun h₁ a1 h₂ a2 hm => by
        have b1 := (mem_iccNat.1 a1).2; have b2 := (mem_iccNat.1 a2).2
        rwa [Nat.mod_eq_of_lt (by clear * - b1 hqp_lt hp5; omega),
          Nat.mod_eq_of_lt (by clear * - b2 hqp_lt hp5; omega)] at hm) r hr

/-- Sharp `+1` upper bound at `N = (3p + 1)q / 2` for both exceptional families: unified helper
taking odd `s` with `(q + 2 - p) / 2 ≤ s` and `3 * s ≤ q`, `d = (p * q + s) / 2`, and
`H ⊆ {2, ..., d - 2}` matching `E_q = {0} ∪ [(q + 2 - s) / 2, (q + s) / 2 - 1]` to
`E_p = [0, (q - p) / 2] ∪ [(p + 2 - s) / 2 + (q - p) / 2, (p + s) / 2 - 1]`. -/
private lemma exceptional_two_block_counterexample {p q s : ℕ}
    (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : s ≤ (q - p) / 2 → q = 3 * p - 2 ∧ s = p - 2) (hs_hi : 3 * s ≤ q)
    (_h3s_ne : 3 * s ≠ q)
    {H : Finset ℕ} (hH_range : ∀ h ∈ H, 2 ≤ h ∧ h ≤ (p * q + s) / 2 - 2)
    (hH_card : H.card = s)
    (hH_modq : ∀ h ∈ H, h % q = 0 ∨ ((q + 2 - s) / 2 ≤ h % q ∧ h % q < (q + s) / 2))
    (hH_injq : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ % q = h₂ % q → h₁ = h₂)
    (hH_modp : ∀ h ∈ H, (s ≤ (q - p) / 2 → 1 ≤ h % p ∧ h % p ≤ s) ∧
      ((q - p) / 2 < s → h % p ≤ (q - p) / 2 ∨
        ((p + 2 - s) / 2 + (q - p) / 2 ≤ h % p ∧ h % p < (p + s) / 2)))
    (hH_injp : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ % p = h₂ % p → h₁ = h₂) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hsp : s < p := by clear * - hq3p hs_hi; omega
  set d := (p * q + s) / 2
  set g := (q + 2 - 3 * s) / 2
  have h2d : 2 * d = p * q + s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
    (by rw [Nat.add_mod, Nat.mul_mod, hodd_p, hodd_q, hodd_s]))
  have hd_def : d = (p * q + s) / 2 := rfl
  have hg1 : 1 ≤ g ∧ 2 * g + 3 * s = q + 2 := by clear * - hodd_q hodd_s hs_hi; omega
  clear_value d g
  have hd4 : 4 ≤ d := by
    have h25 : 25 ≤ p * q := Nat.mul_le_mul hp5 (le_trans hp5 (Nat.le_of_lt hpq))
    clear * - h2d h25; omega
  have hN : 3 * d + g - 1 = (3 * p + 1) * q / 2 := by
    have h1 : (3 * p + 1) * q = 3 * (p * q) + q := by
      rw [← Nat.mul_assoc 3 p q, Nat.add_mul, one_mul]
    have h2 : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    clear * - h2d hg1 h1 h2 hd4; omega
  have hMR : 2 * d + g = p * q + (q + 2 - s) / 2 := by
    clear * - h2d hg1 hodd_q hodd_s hs_hi; omega
  have hHr' : ∀ h ∈ H, 2 ≤ h ∧ h ≤ d - 2 := fun h hh => hd_def ▸ hH_range h hh
  clear hd_def hH_range
  have hsubH : H ⊆ iccNat 0 (d - 1) := fun h hh =>
    mem_iccNat.2 ⟨Nat.zero_le _, le_trans (hHr' h hh).2 (Nat.sub_le_sub_left (leRfl rfl) d)⟩
  have hdisj : Disjoint (iccNat 0 (d - 1) \ H) (iccNat (2 * d + g) (3 * d + g - 1)) :=
    Finset.disjoint_left.2 (fun x h1 h2 => by
      have a1 := (mem_iccNat.1 (Finset.mem_sdiff.1 h1).1).2
      have a2 := (mem_iccNat.1 h2).1
      clear * - a1 a2 hd4; omega)
  have hd1 : 1 ≤ d := le_trans (leRfl rfl) hd4
  have hN' : 3 * d + g - 1 = 2 * d + g + d - 1 := by
    rw [Nat.add_right_comm (2 * d) g d, show 2 * d + d = 3 * d by rw [← Nat.add_one_mul]]
  refine two_block_assemble hd4 hg1.1 hN (by clear * - h2d; omega) hHr' hH_card ?_ ?_
  · have hq_eq : 2 * ((q - 1) / 2) + 1 = q := by
      rw [odd_two_mul_pred_div hodd_q]; clear * - hp5 hpq; omega
    have hdm := odd_div_mod_half hodd_q hodd_p hsp hodd_s (by rwa [Nat.mul_comm p q] at h2d)
    intro r hr; rw [← hq_eq]
    by_cases hst : s ≤ (q - p) / 2
    · rcases hs_lo hst with ⟨hq_e1, hs_e1⟩
      have hbp : (p + s) / 2 = p - 1 := by clear * - hp5 hs_e1; omega
      exact two_block_cyclic_mod (a := 1) (b := p - 1) (c := 0) hd1 hN' hsubH hdisj
        ⟨hdm.1, hdm.2.trans hbp⟩
        (by rw [hMR, show (q + 2 - s) / 2 = p + 1 by clear * - hp5 hq_e1 hs_e1; omega]
            exact mod_eq_of_eq_add_mul (k := q + 1)
              (by rw [Nat.add_mul, one_mul, Nat.mul_comm p q]; clear * -; omega)
              (lt_of_lt_of_le (leRfl rfl) hp5))
        (Nat.zero_le _) (by clear * - hp5; omega) (Nat.sub_le _ _)
        (lt_of_lt_of_le (leRfl rfl) hp5)
        (by clear * - hp5; omega) (by rw [hH_card]; clear * - hp5 hs_e1; omega)
        (fun h hh => Or.inr (by
          have a1 := (hH_modp h hh).1 hst; exact ⟨a1.1, by clear * - a1 hs_e1; omega⟩))
        hH_injp r hr
    · set t := (q - p) / 2
      have h2t : 2 * t = q - p := by clear * - hpq hodd_p hodd_q; omega
      have hlt : t < s := Nat.lt_of_not_ge hst
      clear_value t
      exact two_block_cyclic_mod (a := (p + 2 - s) / 2 + t) (b := (p + s) / 2) (c := t + 1)
        hd1 hN' hsubH hdisj hdm
        (by rw [hMR, show (q + 2 - s) / 2 = (p + 2 - s) / 2 + t by
              clear * - hpq hsp h2t hodd_p hodd_s; omega]
            exact mod_eq_of_eq_add_mul (k := q) (by rw [Nat.mul_comm p q, Nat.add_comm])
              (by clear * - hsp hlt hodd_p hodd_s; omega))
        (by clear * - hsp hodd_p hodd_s; omega)
        (by clear * - hsp hlt hodd_p hodd_s; omega)
        (by clear * - hsp; omega) (by clear * - hsp hlt hodd_p hodd_s; omega)
        (by clear * - hsp hodd_p hodd_s; omega)
        (by rw [hH_card]; clear * - hsp hlt hodd_p hodd_s; omega)
        (fun h hh => ((hH_modp h hh).2 hlt).imp Nat.lt_succ_of_le id) hH_injp r hr
  · have hp_eq : 2 * ((p - 1) / 2) + 1 = p := by
      rw [odd_two_mul_pred_div hodd_p, Nat.sub_add_cancel (le_trans (leRfl rfl) hp5)]
    intro r hr; rw [← hp_eq]
    exact two_block_cyclic_mod (a := (q + 2 - s) / 2) (b := (q + s) / 2) (c := 1)
      hd1 hN' hsubH hdisj
      (odd_div_mod_half hodd_p hodd_q (lt_trans hsp hpq) hodd_s h2d)
      (by rw [hMR]; exact mod_eq_of_eq_add_mul (k := p)
            (by rw [Nat.mul_comm p q, Nat.add_comm]) (by clear * - hpq hs_hi hodd_s; omega))
      (by clear * - hs_hi; omega) (by clear * - hodd_s; omega)
      (by clear * - hs_hi; omega) (by clear * - hp5 hpq hs_hi hodd_s; omega)
      (by clear * - hs_hi hodd_q hodd_s; omega)
      (by rw [hH_card]; clear * - hs_hi hodd_q hodd_s; omega)
      (fun h hh => (hH_modq h hh).imp (fun e => by rw [e]; exact Nat.one_pos) id) hH_injq r hr

/-- Explicit upper bound at `N = (3p + 1)q / 2` for the first exceptional family `q = 3p - 2`
(`p ≥ 5`): `s = p - 2` and `H = {q} ∪ [p + 1, 2p - 3]`. -/
private lemma exceptional_e1_upper {p q : ℕ} (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1)
    (hq_eq : q = 3 * p - 2) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2) A ∧
      ¬ HasUniqueOverlapPoint A := by
  let H := insert q (iccNat (p + 1) (2 * p - 3))
  have hH_mem : ∀ h : ℕ, h ∈ H ↔ h = q ∨ (p + 1 ≤ h ∧ h ≤ 2 * p - 3) := by
    intro h; simp only [H, Finset.mem_insert, mem_iccNat]
  have hpq_lb : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hmodp : ∀ h ∈ H, h % p = if h = q then p - 2 else h - p := by
    intro h hh
    rcases (hH_mem h).1 hh with hhq | hh'
    · rw [hhq, if_pos rfl, show q = 2 * p + (p - 2) by omega, Nat.add_mod, Nat.mul_mod_left,
        zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show p - 2 < p by omega)]
    · rw [if_neg (show h ≠ q by omega)]
      conv_lhs => rw [show h = (h - p) + p by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show h - p < p by omega)]
  have hmodq : ∀ h ∈ H, h % q = if h = q then 0 else h := by
    intro h hh
    rcases (hH_mem h).1 hh with rfl | hh'
    · simp
    · rw [if_neg (show h ≠ q by omega), Nat.mod_eq_of_lt (show h < q by omega)]
  exact exceptional_two_block_counterexample (s := p - 2) (H := H) hp5 (by omega) (by omega)
    hodd_p (by omega) (by omega) (fun _ => ⟨hq_eq, rfl⟩) (by omega) (by omega)
    (fun h hh => by have := (hH_mem h).1 hh; omega)
    (by rw [Finset.card_insert_of_notMem (by rw [mem_iccNat]; omega), card_iccNat]; omega)
    (fun h hh => by
      rw [hmodq h hh]; split_ifs with e
      · exact Or.inl rfl
      · have := ((hH_mem h).1 hh).resolve_left e; exact Or.inr (by omega))
    (fun h₁ h1 h₂ h2 hm => by
      rw [hmodq h₁ h1, hmodq h₂ h2] at hm
      by_cases c1 : h₁ = q <;> by_cases c2 : h₂ = q
      · exact c1.trans c2.symm
      · rw [if_pos c1, if_neg c2] at hm
        exact absurd hm.symm (Nat.ne_of_gt (Nat.pos_of_ne_zero (fun z =>
          absurd (z ▸ (((hH_mem h₂).1 h2).resolve_left c2).1) nofun)))
      · rw [if_neg c1, if_pos c2] at hm
        exact absurd hm (Nat.ne_of_gt (Nat.pos_of_ne_zero (fun z =>
          absurd (z ▸ (((hH_mem h₁).1 h1).resolve_left c1).1) nofun)))
      · rwa [if_neg c1, if_neg c2] at hm)
    (fun h hh => ⟨fun _ => by
      rw [hmodp h hh]; split_ifs with e
      · exact ⟨Nat.le_sub_of_add_le (le_trans (leRfl rfl) hp5), le_rfl⟩
      · have := ((hH_mem h).1 hh).resolve_left e; omega,
      fun hlt => by omega⟩)
    (fun h₁ h1 h₂ h2 hm => by
      rw [hmodp h₁ h1, hmodp h₂ h2] at hm
      have b1 := (hH_mem h₁).1 h1; have b2 := (hH_mem h₂).1 h2
      by_cases c1 : h₁ = q <;> by_cases c2 : h₂ = q
      · exact c1.trans c2.symm
      · rw [if_pos c1, if_neg c2] at hm; have := b2.resolve_left c2; omega
      · rw [if_neg c1, if_pos c2] at hm; have := b1.resolve_left c1; omega
      · rw [if_neg c1, if_neg c2] at hm
        have a1 := b1.resolve_left c1; have a2 := b2.resolve_left c2; omega)

/-- Explicit upper bound at `N = (3p + 1)q / 2 = q^2` for the second exceptional family
`2q = 3p + 1` (`p ≥ 7`, so `p = 4m + 3` and `q = 6m + 5` with `m ≥ 1`). -/
private lemma exceptional_e2_upper {p q : ℕ} (hp7 : 7 ≤ p) (hodd_p : p % 2 = 1)
    (hodd_q : q % 2 = 1) (hq_eq : 2 * q = 3 * p + 1) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2) A ∧
      ¬ HasUniqueOverlapPoint A := by
  set m := (p - 3) / 4
  have hpm : p = 4 * m + 3 := by omega
  have hqm : q = 6 * m + 5 := by clear * - hpm hq_eq; omega
  have hm1 : 1 ≤ m := by clear * - hp7 hpm; omega
  clear_value m
  by_cases hm_eq : m = 1
  · have hp_eq : p = 7 := by rw [hpm, hm_eq]
    have hq_eq' : q = 11 := by rw [hqm, hm_eq]
    subst hp_eq hq_eq'
    let H : Finset ℕ := {16, 22, 28}
    exact exceptional_two_block_counterexample (s := 3) (H := H)
      (leRfl rfl) (leRfl rfl) (leRfl rfl) rfl rfl rfl (fun h => absurd h nofun) (leRfl rfl) nofun
      (fun h hh => by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl <;> exact ⟨leRfl rfl, leRfl rfl⟩)
      rfl
      (fun h hh => by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact Or.inr ⟨leRfl rfl, leRfl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨leRfl rfl, leRfl rfl⟩)
      (fun h₁ h1 h₂ h2 hm' => by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
          first | rfl | exact absurd hm' nofun)
      (fun h hh => ⟨fun g => absurd g nofun, fun _ => by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact Or.inl (leRfl rfl)
        · exact Or.inl (leRfl rfl)
        · exact Or.inl (leRfl rfl)⟩)
      (fun h₁ h1 h₂ h2 hm' => by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
          first | rfl | exact absurd hm' nofun)
  · have hm2 : 2 ≤ m := by omega
    set s := 2 * m + 1 with hs_40
    let f : ℕ → ℕ := fun j =>
      if j = 0 then (2 * m - 1) * q
      else if j ≤ 3 * m + 2 then q + j
      else if j = 3 * m + 3 then 2 * m * q + j
      else if j ≤ 4 * m + 1 then (2 * m + 1) * q + j
      else 4 * q + j
    let Eq := insert 0 (iccNat (2 * m + 3) (4 * m + 2))
    let H := Eq.image f
    have hEq_mem : ∀ j : ℕ, j ∈ Eq ↔ j = 0 ∨ (2 * m + 3 ≤ j ∧ j ≤ 4 * m + 2) := by
      intro j; simp only [Eq, Finset.mem_insert, mem_iccNat]
    have hf_modq : ∀ j ∈ Eq, f j % q = j := by
      intro j hj
      have hjq : j < q := by have := (hEq_mem j).1 hj; omega
      simp only [f]; split_ifs with c1 c2 c3 c4
      · subst c1; exact Nat.mul_mod_left _ q
      · exact mod_eq_of_eq_add_mul (k := 1) (by rw [one_mul, Nat.add_comm]) hjq
      · exact mod_eq_of_eq_add_mul (Nat.add_comm _ _) hjq
      · exact mod_eq_of_eq_add_mul (Nat.add_comm _ _) hjq
      · exact mod_eq_of_eq_add_mul (Nat.add_comm _ _) hjq
    have hf_modp : ∀ j ∈ Eq, f j % p =
        if j = 0 then 3 * m + 1
        else if j ≤ 3 * m + 2 then j - (2 * m + 1)
        else if j = 3 * m + 3 then 0
        else if j ≤ 4 * m + 1 then j - (m + 1)
        else 1 := by
      intro j hj
      have hj' := (hEq_mem j).1 hj
      have hlt : j < p ∧ m < p ∧ 2 * m + 2 < p ∧ 2 < p := by omega
      have hqp : q % p = 2 * m + 2 :=
        mod_eq_of_eq_add_mul (k := 1) (by omega) hlt.2.2.1
      have h2qp : (2 * q) % p = 1 :=
        hq_eq ▸ mod_eq_of_eq_add_mul (Nat.add_comm _ _) (lt_trans (leRfl rfl) hlt.2.2.2)
      have h2kq : ∀ k : ℕ, (2 * k * q) % p = k % p := fun k => by
        rw [Nat.mul_assoc, Nat.mul_comm k q, ← Nat.mul_assoc, Nat.mul_comm (2 * q) k,
          Nat.mul_mod, h2qp, mul_one, Nat.mod_mod]
      simp only [f]; split_ifs with c1 c2 c3 c4
      · rw [show (2 * m - 1) * q = 2 * (m - 1) * q + q by
          rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.add_mul, one_mul],
          Nat.add_mod, h2kq (m - 1), hqp,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt.2.1),
          show m - 1 + (2 * m + 2) = 3 * m + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.add_mod, hqp, Nat.mod_eq_of_lt hlt.1]
        exact mod_eq_of_eq_add_mul (k := 1) (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) hlt.1)
      · rw [Nat.add_mod, h2kq m, Nat.mod_eq_of_lt hlt.2.1, Nat.mod_eq_of_lt hlt.1,
          show m + j = p by omega, Nat.mod_self]
      · rw [show (2 * m + 1) * q = 2 * m * q + q by rw [Nat.add_mul, one_mul],
          Nat.add_assoc, Nat.add_mod, h2kq m, Nat.mod_eq_of_lt hlt.2.1,
          Nat.add_mod q j, hqp, Nat.mod_eq_of_lt hlt.1,
          mod_eq_of_eq_add_mul (a := 2 * m + 2 + j) (k := 1) (r := j - (2 * m + 1))
            (by rw [one_mul]; omega) (lt_of_le_of_lt (Nat.sub_le _ _) hlt.1),
          show m + (j - (2 * m + 1)) = j - (m + 1) by omega,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt.1)]
      · rw [show 4 * q = 2 * 2 * q from rfl, Nat.add_mod, h2kq 2, Nat.mod_eq_of_lt hlt.2.2.2,
          Nat.mod_eq_of_lt hlt.1]
        exact mod_eq_of_eq_add_mul (k := 1) (by omega) (lt_trans (leRfl rfl) hlt.2.2.2)
    have hf_range : ∀ j ∈ Eq, 2 ≤ f j ∧ f j ≤ (p * q + s) / 2 - 2 := by
      intro j hj
      have hj' := (hEq_mem j).1 hj
      have hd_eq : (p * q + s) / 2 = (2 * m + 1) * q + (4 * m + 3) := by
        have h1 : p * q + s = 2 * ((2 * m + 1) * q + (4 * m + 3)) := by
          rw [hpm, Nat.mul_add 2, ← Nat.mul_assoc 2, show 2 * (2 * m + 1) = 4 * m + 2 by omega,
            show (4 * m + 3) * q = (4 * m + 2) * q + q by
              rw [show 4 * m + 3 = (4 * m + 2) + 1 from rfl, Nat.add_mul, one_mul]]
          omega
        omega
      rw [hd_eq]
      simp only [f]
      have h5q' : 5 * q ≤ (2 * m + 1) * q :=
        Nat.mul_le_mul_right q (by clear * - hm2; omega)
      clear_value s
      split_ifs with c1 c2 c3 c4
      · have a1 : 3 * q ≤ (2 * m - 1) * q := Nat.mul_le_mul_right q (by clear * - hm2; omega)
        have a2 : (2 * m - 1) * q + 2 * q = (2 * m + 1) * q := by
          rw [← Nat.add_mul, show 2 * m - 1 + 2 = 2 * m + 1 by clear * - hm2; omega]
        clear * - a1 a2 hqm hm2; omega
      · clear * - h5q' c2 hqm hm2; omega
      · have a1 : 2 * m * q + q = (2 * m + 1) * q := by rw [Nat.add_mul, one_mul]
        have a2 : 4 * q ≤ 2 * m * q := Nat.mul_le_mul_right q (by clear * - hm2; omega)
        clear * - a1 a2 c3 hqm hm2; omega
      · clear * - h5q' c4 hqm hm2; omega
      · clear * - h5q' hj' c1 hqm hm2; omega
    have hf_injq : ∀ j₁ ∈ Eq, ∀ j₂ ∈ Eq, f j₁ % q = f j₂ % q → j₁ = j₂ :=
      fun j₁ h1 j₂ h2 h => by rw [hf_modq j₁ h1, hf_modq j₂ h2] at h; exact h
    let ginv : ℕ → ℕ := fun r =>
      if r = 0 then 3 * m + 3 else if r = 1 then 4 * m + 2
      else if r ≤ m + 1 then r + (2 * m + 1) else if r = 3 * m + 1 then 0 else r + (m + 1)
    have hginv : ∀ j ∈ Eq, ginv (f j % p) = j := fun j hj => by
      have hj' := (hEq_mem j).1 hj
      rw [hf_modp j hj]; clear_value s; clear * - hj' hm2
      split_ifs with c1 c2 c3 c4
      · dsimp only [ginv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; exact c1.symm
      · have hj2 := hj'.resolve_left c1
        dsimp only [ginv]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · exact c3.symm
      · have hj2 := hj'.resolve_left c1; dsimp only [ginv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · have hj2 := hj'.resolve_left c1; dsimp only [ginv]
        rw [if_neg nofun, if_pos rfl]; omega
    have hf_injp : ∀ j₁ ∈ Eq, ∀ j₂ ∈ Eq, f j₁ % p = f j₂ % p → j₁ = j₂ :=
      fun j₁ h1 j₂ h2 h => by rw [← hginv j₁ h1, ← hginv j₂ h2, h]
    exact exceptional_two_block_counterexample (s := s) (H := H)
      (by omega) (by omega) (by omega) hodd_p hodd_q (by omega)
      (fun h => by omega) (by omega) (by omega)
      (fun h hh => by rcases Finset.mem_image.1 hh with ⟨j, hj, rfl⟩; exact hf_range j hj)
      (by
        rw [Finset.card_image_of_injOn (fun j₁ h1 j₂ h2 h => hf_injq j₁ h1 j₂ h2 (by rw [h])),
          Finset.card_insert_of_notMem (by rw [mem_iccNat]; omega), card_iccNat]; omega)
      (fun h hh => by
        rcases Finset.mem_image.1 hh with ⟨j, hj, rfl⟩
        rw [hf_modq j hj]; have := (hEq_mem j).1 hj; omega)
      (fun h₁ h1 h₂ h2 hm' => by
        rcases Finset.mem_image.1 h1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨j₂, hj₂, rfl⟩
        rw [hf_injq j₁ hj₁ j₂ hj₂ hm'])
      (fun h hh => by
        rcases Finset.mem_image.1 hh with ⟨j, hj, rfl⟩
        refine ⟨fun hle => by clear_value s; clear * - hle hs_40 hpm hqm hm2; omega, fun _ => ?_⟩
        rw [hf_modp j hj]; have hj' := (hEq_mem j).1 hj
        clear_value s; clear * - hj' hs_40 hpm hqm hm2
        split_ifs with c1 c2 c3 c4
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
        · exact Or.inl (by omega))
      (fun h₁ h1 h₂ h2 hm' => by
        rcases Finset.mem_image.1 h1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨j₂, hj₂, rfl⟩
        rw [hf_injp j₁ hj₁ j₂ hj₂ hm'])

/-! ### Section 5: Generic `5 ≤ p < q < 3p` upper bound via explicit matchings and Hall in `ℤ_p` -/

/-- Indexed hole-matching wrapper around `generic_two_block_counterexample`: assigning a quotient
`mf idx` to each `idx < s` produces `h = mf idx * q + ((q - s) / 2 + idx)`, whose mod-`q` residue
and injectivity are automatic. -/
private lemma indexed_hole_counterexample {p q s : ℕ}
    (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    (mf : ℕ → ℕ)
    (hrange : ∀ idx < s,
      2 ≤ mf idx * q + ((q - s) / 2 + idx) ∧
        mf idx * q + ((q - s) / 2 + idx) ≤ (p * q + s) / 2 - 2)
    (hmodp : ∀ idx < s,
      let r := (mf idx * q + ((q - s) / 2 + idx)) % p
      r < (q - p) / 2 ∨ ((p - s) / 2 + (q - p) / 2 ≤ r ∧ r < (p + s) / 2))
    (hinjp : ∀ i₁ < s, ∀ i₂ < s,
      (mf i₁ * q + ((q - s) / 2 + i₁)) % p = (mf i₂ * q + ((q - s) / 2 + i₂)) % p → i₁ = i₂) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  let g : ℕ → ℕ := fun idx => mf idx * q + ((q - s) / 2 + idx)
  have hg_modq : ∀ idx < s, g idx % q = (q - s) / 2 + idx := by
    intro idx hidx
    simp only [g]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hg_inj : Set.InjOn g (Finset.range s : Set ℕ) := by
    intro i₁ h1 i₂ h2 heq
    rw [Finset.mem_coe, Finset.mem_range] at h1 h2
    have := hg_modq i₁ h1 ▸ hg_modq i₂ h2 ▸ congrArg (fun x => x % q) heq
    omega
  refine generic_two_block_counterexample hp5 hpq hq3p hodd_p hodd_q hodd_s hs_lo hs_hi
    (H := (Finset.range s).image g)
    (fun h hh => by
      rcases Finset.mem_image.1 hh with ⟨i, hi, rfl⟩
      exact hrange i (Finset.mem_range.1 hi))
    (by rw [Finset.card_image_of_injOn hg_inj, Finset.card_range])
    (fun h hh => by
      rcases Finset.mem_image.1 hh with ⟨i, hi, rfl⟩
      have his := Finset.mem_range.1 hi
      rw [hg_modq i his]; omega)
    (fun h₁ h1 h₂ h2 hm => by
      rcases Finset.mem_image.1 h1 with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨i₂, hi₂, rfl⟩
      have h1s := Finset.mem_range.1 hi₁
      have h2s := Finset.mem_range.1 hi₂
      rw [hg_modq i₁ h1s, hg_modq i₂ h2s] at hm
      congr 1; omega)
    (fun h hh => by
      rcases Finset.mem_image.1 hh with ⟨i, hi, rfl⟩
      exact hmodp i (Finset.mem_range.1 hi))
    (fun h₁ h1 h₂ h2 hm => by
      rcases Finset.mem_image.1 h1 with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨i₂, hi₂, rfl⟩
      rw [hinjp i₁ (Finset.mem_range.1 hi₁) i₂ (Finset.mem_range.1 hi₂) hm])

/-- List-backed finite specialization of `indexed_hole_counterexample` for small concrete pairs. -/
private lemma list_hole_counterexample {p q s : ℕ} (ms : List ℕ)
    (hbasic : 5 ≤ p ∧ p < q ∧ q < 3 * p ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ s % 2 = 1 ∧
      (q - p) / 2 ≤ s ∧ 3 * s ≤ q - 2)
    (hrange : ∀ idx < s,
      2 ≤ ms.getD idx 0 * q + ((q - s) / 2 + idx) ∧
        ms.getD idx 0 * q + ((q - s) / 2 + idx) ≤ (p * q + s) / 2 - 2)
    (hmodp : ∀ idx < s,
      let r := (ms.getD idx 0 * q + ((q - s) / 2 + idx)) % p
      r < (q - p) / 2 ∨ ((p - s) / 2 + (q - p) / 2 ≤ r ∧ r < (p + s) / 2))
    (hinjp : ∀ i₁ < s, ∀ i₂ < s,
      (ms.getD i₁ 0 * q + ((q - s) / 2 + i₁)) % p =
        (ms.getD i₂ 0 * q + ((q - s) / 2 + i₂)) % p → i₁ = i₂) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A :=
  indexed_hole_counterexample hbasic.1 hbasic.2.1 hbasic.2.2.1 hbasic.2.2.2.1 hbasic.2.2.2.2.1
    hbasic.2.2.2.2.2.1 hbasic.2.2.2.2.2.2.1 hbasic.2.2.2.2.2.2.2 (fun idx => ms.getD idx 0)
    hrange hmodp hinjp

private def checkHoleGo (p q t lo hi d2 j : ℕ) (seen : List ℕ) : List ℕ → Bool
  | [] => true
  | m :: rest =>
    let h := m * q + j
    let r := h % p
    Nat.ble 2 h && Nat.ble h d2 &&
      (Nat.ble (r + 1) t || (Nat.ble lo r && Nat.ble (r + 1) hi)) &&
      seen.all (fun x => r != x) &&
      checkHoleGo p q t lo hi d2 (j + 1) (r :: seen) rest

private lemma checkHoleGo_spec {p q t lo hi d2 : ℕ} :
    ∀ (ms : List ℕ) (j : ℕ) (seen : List ℕ), checkHoleGo p q t lo hi d2 j seen ms = true →
      (∀ idx < ms.length,
        let h := ms.getD idx 0 * q + (j + idx)
        let r := h % p
        (2 ≤ h ∧ h ≤ d2) ∧ (r < t ∨ (lo ≤ r ∧ r < hi)) ∧ ∀ x ∈ seen, r ≠ x) ∧
      (∀ i₁ < ms.length, ∀ i₂ < ms.length,
        (ms.getD i₁ 0 * q + (j + i₁)) % p = (ms.getD i₂ 0 * q + (j + i₂)) % p → i₁ = i₂)
  | [], _, _, _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m :: rest, j, seen, hok => by
    simp only [checkHoleGo, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      List.all_eq_true, bne_iff_ne] at hok
    rcases hok with ⟨⟨⟨⟨hb1, hb2⟩, hmod⟩, hns⟩, hrec⟩
    rcases checkHoleGo_spec rest (j + 1) ((m * q + j) % p :: seen) hrec with ⟨hent, hinj⟩
    have hget : ∀ k : ℕ, (m :: rest).getD (k + 1) 0 = rest.getD k 0 := fun _ => rfl
    refine ⟨fun idx hidx => ?_, fun i₁ h1 i₂ h2 heq => ?_⟩
    · cases idx with
      | zero =>
        refine ⟨⟨hb1, hb2⟩, ?_, hns⟩
        rcases hmod with hm1 | ⟨hm1, hm2⟩
        · exact Or.inl (Nat.lt_of_succ_le hm1)
        · exact Or.inr ⟨hm1, Nat.lt_of_succ_le hm2⟩
      | succ k =>
        have hk := hent k (Nat.lt_of_succ_lt_succ hidx)
        rw [hget k, add_succ_eq_succ_add j k]
        exact ⟨hk.1, hk.2.1, fun x hx => hk.2.2 x (List.mem_cons_of_mem _ hx)⟩
    · cases i₁ with
      | zero =>
        cases i₂ with
        | zero => rfl
        | succ k₂ =>
          have hk := (hent k₂ (Nat.lt_of_succ_lt_succ h2)).2.2 _ List.mem_cons_self
          rw [hget k₂, add_succ_eq_succ_add j k₂] at heq
          exact absurd heq.symm hk
      | succ k₁ =>
        cases i₂ with
        | zero =>
          have hk := (hent k₁ (Nat.lt_of_succ_lt_succ h1)).2.2 _ List.mem_cons_self
          rw [hget k₁, add_succ_eq_succ_add j k₁] at heq
          exact absurd heq hk
        | succ k₂ =>
          rw [hget k₁, hget k₂, add_succ_eq_succ_add j k₁,
            add_succ_eq_succ_add j k₂] at heq
          exact congrArg Nat.succ
            (hinj k₁ (Nat.lt_of_succ_lt_succ h1) k₂ (Nat.lt_of_succ_lt_succ h2) heq)

private def checkHoleList (p q s : ℕ) (ms : List ℕ) : Bool :=
  Nat.ble 5 p && Nat.ble (p + 1) q && Nat.ble (q + 1) (3 * p) &&
    (p % 2 == 1) && (q % 2 == 1) && (s % 2 == 1) &&
    Nat.ble ((q - p) / 2) s && Nat.ble (3 * s) (q - 2) &&
    (ms.length == s) &&
    checkHoleGo p q ((q - p) / 2) ((p - s) / 2 + (q - p) / 2) ((p + s) / 2)
      ((p * q + s) / 2 - 2) ((q - s) / 2) [] ms

private lemma counterexample_of_checkHoleList {p q s : ℕ} (ms : List ℕ)
    (hchk : checkHoleList p q s ms = true) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  simp only [checkHoleList, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hlen⟩, hgo⟩
  rcases checkHoleGo_spec ms ((q - s) / 2) [] hgo with ⟨hent, hinj⟩
  rw [hlen] at hent hinj
  exact list_hole_counterexample ms ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    (fun idx hidx => (hent idx hidx).1)
    (fun idx hidx => (hent idx hidx).2.1)
    hinj

/-- Helper computing `(m * q + j) % p` from `((m * (q - p) + j) % p)` when `p ≤ q`. -/
private lemma mul_add_mod_of_sub {p q : ℕ} (hpq : p ≤ q) (m j : ℕ) :
    (m * q + j) % p = (m * (q - p) + j) % p := by
  have hq : q = (q - p) + p := by omega
  conv_lhs => rw [hq, Nat.mul_add, Nat.add_right_comm, Nat.add_mod, Nat.mul_mod_left, add_zero,
    Nat.mod_mod]

/-- Helper upper bound `m * q + j ≤ (p * q + s) / 2 - 2` whenever `2 * m + 1 ≤ p` and
`j + 2 ≤ (q + s) / 2` (with `p, q, s` odd). -/
private lemma hole_upper_of_le {p q s m j : ℕ} (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hodd_s : s % 2 = 1) (hm : m ≤ (p - 1) / 2)
    (hj : j + 2 ≤ (q + s) / 2 ∨ (m + 1 ≤ (p - 1) / 2 ∧ j + 2 ≤ q + (q + s) / 2)) :
    m * q + j ≤ (p * q + s) / 2 - 2 := by
  have hqpq : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
  have h2 : 2 * (((p - 1) / 2) * q) = p * q - q := by
    rw [← Nat.mul_assoc, odd_two_mul_pred_div hodd_p]
    have : (p - 1) * q + q = p * q := by
      rw [show (p - 1) * q + q = (p - 1 + 1) * q by rw [Nat.add_mul, one_mul],
        show p - 1 + 1 = p by omega]
    omega
  have hpqs : (p * q + s) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod, hodd_p, hodd_q, hodd_s]
  rcases hj with hj | ⟨hm1, hj⟩
  · have hmul : m * q ≤ ((p - 1) / 2) * q := Nat.mul_le_mul_right q hm
    omega
  · have hmul : (m + 1) * q ≤ ((p - 1) / 2) * q := Nat.mul_le_mul_right q hm1
    rw [Nat.add_mul, one_mul] at hmul
    omega

/-- Family F0: when `p ≡ 1 (mod 4)` and `t = (q - p) / 2` is odd with `3 * t ≤ q - 2`, choosing
`s = t` and constant quotient `m = p / 4` maps `E_q` bijectively onto `[0, t - 1]` mod `p`. -/
private lemma generic_family_f0 {p q : ℕ} (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hp4 : p % 4 = 1) (hodd_q : q % 2 = 1) (ht_odd : ((q - p) / 2) % 2 = 1)
    (ht_hi : 3 * ((q - p) / 2) ≤ q - 2) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  set t := (q - p) / 2 with hs_41
  set u := p / 4 with hs_42
  have hpu : p = 4 * u + 1 := by omega
  have hqp : q - p = 2 * t := by omega
  have hres : ∀ idx < t, (u * q + ((q - t) / 2 + idx)) % p = idx := by
    intro idx hidx
    rw [mul_add_mod_of_sub (Nat.le_of_lt hpq), hqp]
    have heq : u * (2 * t) + ((q - t) / 2 + idx) = idx + ((t + 1) / 2) * p := by
      have h1 : u * (2 * t) = (2 * u) * t := by
        rw [← Nat.mul_assoc, Nat.mul_comm u 2, Nat.mul_assoc]
      have h2 : ((t + 1) / 2) * p = ((t + 1) / 2) * (4 * u) + (t + 1) / 2 := by
        rw [hpu, Nat.mul_add, Nat.mul_one]
      have h3 : ((t + 1) / 2) * (4 * u) = (2 * u) * t + 2 * u := by
        rw [Nat.mul_assoc 2 2 u, ← Nat.mul_assoc,
          show ((t + 1) / 2) * 2 = t + 1 by omega, Nat.mul_comm, Nat.mul_add, Nat.mul_one]
      omega
    rw [heq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine indexed_hole_counterexample (s := t) hp5 hpq hq3p (by omega) hodd_q ht_odd le_rfl ht_hi
    (fun _ => u) (fun idx hidx => ⟨by omega, hole_upper_of_le (by omega) hodd_q ht_odd (by omega)
      (by omega)⟩)
    (fun idx hidx => by dsimp only; rw [hres idx hidx]; exact Or.inl hidx)
    (fun i₁ h1 i₂ h2 hm => by rw [hres i₁ h1, hres i₂ h2] at hm; exact hm)

/-- Two-piece hole-matching template: `mf idx = 0` for `idx ≤ c` and `mf idx = M` for `idx > c`,
landing on `[A₀, A₀ + c]` and `[0, s - c - 2]` mod `p` respectively. -/
private lemma two_piece_hole_counterexample {p q s c M A₀ : ℕ}
    (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2) (hM : M + 1 ≤ (p - 1) / 2)
    (hb : c + 1 < s ∧ s - (c + 1) ≤ (q - p) / 2 ∧
      (p - s) / 2 + (q - p) / 2 ≤ A₀ ∧ A₀ + c < (p + s) / 2 ∧ (q - s) / 2 = A₀)
    (h1 : ∀ idx, c < idx → idx < s → (M * (q - p) + (A₀ + idx)) % p = idx - (c + 1)) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  let mf : ℕ → ℕ := fun idx => if idx ≤ c then 0 else M
  have hres : ∀ idx < s, (mf idx * q + ((q - s) / 2 + idx)) % p =
      if idx ≤ c then A₀ + idx else idx - (c + 1) := by
    intro idx hidx
    rw [mul_add_mod_of_sub (Nat.le_of_lt hpq), hb.2.2.2.2]
    dsimp only [mf]; split_ifs with hc
    · rw [zero_mul, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · exact h1 idx (Nat.lt_of_not_ge hc) hidx
  have hqs : (q - s) / 2 + s = (q + s) / 2 ∧ 2 ≤ A₀ := by omega
  refine indexed_hole_counterexample (s := s) hp5 hpq hq3p hodd_p hodd_q hodd_s hs_lo hs_hi mf
    (fun idx hidx => ⟨by
        rw [hb.2.2.2.2]
        exact le_trans hqs.2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)),
      hole_upper_of_le hodd_p hodd_q hodd_s
        (by dsimp only [mf]; split_ifs with _
            · exact Nat.zero_le _
            · exact Nat.le_of_succ_le hM)
        (by
          dsimp only [mf]; split_ifs with hc
          · exact Or.inl (by omega)
          · exact Or.inr ⟨hM, by omega⟩)⟩)
    (fun idx hidx => by
      dsimp only; rw [hres idx hidx]; split_ifs with hc
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
    (fun i₁ a1 i₂ a2 hm => by
      rw [hres i₁ a1, hres i₂ a2] at hm
      by_cases c1 : i₁ ≤ c <;> by_cases c2 : i₂ ≤ c <;>
        simp only [c1, c2, ↓reduceIte] at hm <;> omega)

/-- Recursive specification for a fixed-length explicit symbolic hole matching. -/
private def symHoleSpec (p d t lo hi mlim j : ℕ) : List ℕ → List ℕ → List ℕ → Prop
  | [], [], _ => True
  | m :: ms, r :: rs, seen =>
      m + 1 ≤ mlim ∧ (m * d + j) % p = r ∧ (r < t ∨ (lo ≤ r ∧ r < hi)) ∧
        (∀ x ∈ seen, r ≠ x) ∧ symHoleSpec p d t lo hi mlim (j + 1) ms rs (r :: seen)
  | _, _, _ => False

private lemma symHoleSpec_sound {p q : ℕ} (s : ℕ)
    (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    (ms rs : List ℕ) (hlen : ms.length = s)
    (hspec : symHoleSpec p (q - p) ((q - p) / 2) ((p - s) / 2 + (q - p) / 2) ((p + s) / 2)
      ((p - 1) / 2) ((q - s) / 2) ms rs []) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hgo : ∀ (l₁ l₂ seen : List ℕ) (j : ℕ), j + l₁.length ≤ (q + s) / 2 → 2 ≤ j →
      symHoleSpec p (q - p) ((q - p) / 2) ((p - s) / 2 + (q - p) / 2) ((p + s) / 2)
        ((p - 1) / 2) j l₁ l₂ seen →
      (∀ idx (h : idx < l₁.length),
        (2 ≤ l₁[idx] * q + (j + idx) ∧ l₁[idx] * q + (j + idx) ≤ (p * q + s) / 2 - 2) ∧
        ((l₁[idx] * q + (j + idx)) % p < (q - p) / 2 ∨
          ((p - s) / 2 + (q - p) / 2 ≤ (l₁[idx] * q + (j + idx)) % p ∧
            (l₁[idx] * q + (j + idx)) % p < (p + s) / 2)) ∧
        (∀ x ∈ seen, (l₁[idx] * q + (j + idx)) % p ≠ x)) ∧
      (∀ i₁ (h1 : i₁ < l₁.length) i₂ (h2 : i₂ < l₁.length),
        (l₁[i₁] * q + (j + i₁)) % p = (l₁[i₂] * q + (j + i₂)) % p → i₁ = i₂) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro _ _ _ _ _ _
      exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | cons m ms ih =>
      intro l₂ seen j hjlen hj2 hs
      cases l₂ with
      | nil => exact False.elim hs
      | cons r rs =>
        rcases hs with ⟨hm, hmr, hmem, hfresh, hrest⟩
        have hmr' : (m * q + j) % p = r := by rwa [mul_add_mod_of_sub (Nat.le_of_lt hpq)]
        rcases ih rs (r :: seen) (j + 1)
          (by rw [List.length_cons, add_succ_eq_succ_add] at hjlen; exact hjlen)
          (Nat.le_succ_of_le hj2) hrest with ⟨hent, hinj⟩
        refine ⟨fun idx hidx => ?_, fun i₁ h1 i₂ h2 heq => ?_⟩
        · cases idx with
          | zero =>
            refine ⟨⟨le_trans hj2 (Nat.le_add_left _ _),
              hole_upper_of_le hodd_p hodd_q hodd_s (Nat.le_of_succ_le hm)
                (Or.inr ⟨hm, by rw [List.length_cons] at hjlen; omega⟩)⟩, ?_, ?_⟩
            · dsimp only [List.getElem_cons_zero]; rw [Nat.add_zero, hmr']; exact hmem
            · dsimp only [List.getElem_cons_zero]; rw [Nat.add_zero, hmr']; exact hfresh
          | succ k =>
            have hk := hent k (Nat.lt_of_succ_lt_succ hidx)
            dsimp only [List.getElem_cons_succ]; rw [add_succ_eq_succ_add j k]
            exact ⟨hk.1, hk.2.1, fun x hx => hk.2.2 x (List.mem_cons_of_mem _ hx)⟩
        · cases i₁ with
          | zero =>
            cases i₂ with
            | zero => rfl
            | succ k₂ =>
              have hk := (hent k₂ (Nat.lt_of_succ_lt_succ h2)).2.2 r List.mem_cons_self
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              rw [Nat.add_zero, hmr', add_succ_eq_succ_add j k₂] at heq
              exact absurd heq.symm hk
          | succ k₁ =>
            cases i₂ with
            | zero =>
              have hk := (hent k₁ (Nat.lt_of_succ_lt_succ h1)).2.2 r List.mem_cons_self
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero, hmr'] at heq
              rw [add_succ_eq_succ_add j k₁] at heq; exact absurd heq hk
            | succ k₂ =>
              simp only [List.getElem_cons_succ] at heq
              rw [add_succ_eq_succ_add j k₁, add_succ_eq_succ_add j k₂] at heq
              exact congrArg Nat.succ
                (hinj k₁ (Nat.lt_of_succ_lt_succ h1) k₂ (Nat.lt_of_succ_lt_succ h2) heq)
  subst hlen
  rcases hgo ms rs [] ((q - ms.length) / 2) (by omega) (by omega) hspec with ⟨hent, hinj⟩
  have hgd : ∀ idx (h : idx < ms.length), ms.getD idx 0 = ms[idx] := fun idx h => by simp [h]
  exact list_hole_counterexample ms ⟨hp5, hpq, hq3p, hodd_p, hodd_q, hodd_s, hs_lo, hs_hi⟩
    (fun idx h => by rw [hgd idx h]; exact (hent idx h).1)
    (fun idx h => by dsimp only; rw [hgd idx h]; exact (hent idx h).2.1)
    (fun i₁ a1 i₂ a2 h => by rw [hgd i₁ a1, hgd i₂ a2] at h; exact hinj i₁ a1 i₂ a2 h)

private lemma generic_family_f1 {p q : ℕ} (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    (hq3 : q % 3 ≠ 0) (hq : q = p + 2) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hodd_q : q % 2 = 1 := by rw [hq, Nat.add_mod, hodd_p]
  have hpq : p < q := by rw [hq]; exact Nat.lt_add_of_pos_right (leRfl rfl)
  have hq3p : q < 3 * p := by omega
  have ht1 : (q - p) / 2 = 1 := by rw [hq, Nat.add_sub_cancel_left]
  by_cases hp_eq : p = 5
  · subst hp_eq; subst hq; exact counterexample_of_checkHoleList (s := 1) [1] rfl
  · by_cases hp4 : p % 4 = 1
    · exact generic_family_f0 hp5 hpq hq3p hp4 hodd_q (by rw [ht1]) (by rw [ht1]; omega)
    · set u := p / 4
      have hpu : p = 4 * u + 3 ∧ 2 ≤ u := by clear * - hp5 hodd_p hq3 hq hp_eq hp4; omega
      clear_value u
      exact two_piece_hole_counterexample (s := 3) (c := 1) (M := u) (A₀ := 2 * u + 1)
        hp5 hpq hq3p hodd_p hodd_q rfl (by rw [ht1]; exact leRfl rfl) (by omega)
        (by omega) ⟨leRfl rfl, by rw [ht1], by omega, by omega, by omega⟩
        (fun idx h1 h2 => mod_eq_of_eq_add_mul (k := 1)
          (by rw [hq, Nat.add_sub_cancel_left]; omega) (by omega))

/-- Family F2: cousin primes `q = p + 4` for every odd `p ≥ 11`. -/
private lemma generic_family_f2 {p q : ℕ} (hp11 : 11 ≤ p) (hodd_p : p % 2 = 1) (hq : q = p + 4) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hp5 : 5 ≤ p := le_trans (leRfl rfl) hp11
  have hpq : p < q := by rw [hq]; exact Nat.lt_add_of_pos_right (leRfl rfl)
  have hodd_q : q % 2 = 1 := by rw [hq, Nat.add_mod, hodd_p]
  have hd : q - p = 4 := by rw [hq, Nat.add_sub_cancel_left]
  have ht : (q - p) / 2 = 2 := by rw [hd]
  have hq3p : q < 3 * p := by omega
  have hhi3 : 3 * 3 ≤ q - 2 := by omega
  have hlo3 : (q - p) / 2 ≤ 3 := by rw [ht]; exact leRfl rfl
  have hp1 : 1 < p := lt_of_lt_of_le (leRfl rfl) hp5
  have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp1
  set u := p / 8
  set r8 := p % 8
  have hdr8 : p = 8 * u + r8 ∧ r8 < 8 := ⟨(Nat.div_add_mod p 8).symm, Nat.mod_lt p (leRfl rfl)⟩
  clear_value u r8
  have hcases : (p = 8 * u + 1 ∧ 2 ≤ u) ∨ (p = 8 * u + 3 ∧ 1 ≤ u) ∨
      (p = 8 * u + 5 ∧ 1 ≤ u) ∨ (p = 8 * u + 7 ∧ 1 ≤ u) := by
    clear * - hp11 hodd_p hdr8; omega
  clear hdr8
  rcases hcases with ⟨hp, hu⟩ | ⟨hp, hu⟩ | ⟨hp, hu⟩ | ⟨hp, hu⟩
  · exact two_piece_hole_counterexample (s := 3) (c := 0) (M := 3 * u) (A₀ := 4 * u + 1)
      hp5 hpq hq3p hodd_p hodd_q rfl hlo3 hhi3 (by omega)
      ⟨leRfl rfl, by rw [ht], by omega, by omega, by omega⟩
      (fun idx h1 h2 => mod_eq_of_eq_add_mul (k := 2) (by rw [hd]; omega) (by omega))
  · exact two_piece_hole_counterexample (s := 3) (c := 0) (M := u) (A₀ := 4 * u + 2)
      hp5 hpq hq3p hodd_p hodd_q rfl hlo3 hhi3 (by omega)
      ⟨leRfl rfl, by rw [ht], by omega, by omega, by omega⟩
      (fun idx h1 h2 => mod_eq_of_eq_add_mul (k := 1) (by rw [hd]; omega) (by omega))
  · have hm : 3 * u + 2 + 1 ≤ (p - 1) / 2 ∧ 2 * u + 1 + 1 ≤ (p - 1) / 2 ∧
        u + 1 ≤ (p - 1) / 2 := by omega
    have hb : (q - 3) / 2 = 4 * u + 3 ∧ (p - 3) / 2 + 2 = 4 * u + 3 ∧
        (p + 3) / 2 = 4 * u + 4 ∧ 4 * u + 3 < p := by omega
    refine symHoleSpec_sound 3 hp5 hpq hq3p hodd_p hodd_q rfl hlo3 hhi3
      [3 * u + 2, 2 * u + 1, u] [1, 4 * u + 3, 0] rfl ?_
    rw [ht, hb.1, hb.2.1, hb.2.2.1, hd]
    exact ⟨hm.1, mod_eq_of_eq_add_mul (k := 2) (by omega) hp1, Or.inl (leRfl rfl), nofun,
      hm.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hb.2.2.2,
      Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩, by simp,
      hm.2.2, mod_eq_of_eq_add_mul (k := 1) (by omega) hp0,
      Or.inl (leRfl rfl), by simp, trivial⟩
  · have hm : 3 * u + 2 + 1 ≤ (p - 1) / 2 ∧ 2 * u + 1 + 1 ≤ (p - 1) / 2 ∧
        u + 1 + 1 ≤ (p - 1) / 2 ∧ 1 ≤ (p - 1) / 2 := by omega
    have hb : (q - 5) / 2 = 4 * u + 3 ∧ (p - 5) / 2 + 2 = 4 * u + 3 ∧
        (p + 5) / 2 = 4 * u + 6 ∧ 4 * u + 5 < p := by omega
    refine symHoleSpec_sound 5 hp5 hpq hq3p hodd_p hodd_q rfl (by rw [ht]; exact leRfl rfl)
      (by omega) [0, u + 1, 0, 3 * u + 2, 2 * u + 1]
      [4 * u + 3, 1, 4 * u + 5, 0, 4 * u + 4] rfl ?_
    rw [ht, hb.1, hb.2.1, hb.2.2.1, hd]
    exact ⟨hm.2.2.2, mod_eq_of_eq_add_mul (k := 0) (by simp) (lt_trans (by simp) hb.2.2.2),
      Or.inr ⟨le_rfl, by simp⟩, nofun,
      hm.2.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hp1, Or.inl (leRfl rfl), by simp,
      hm.2.2.2, mod_eq_of_eq_add_mul (k := 0) (by simp) hb.2.2.2,
      Or.inr ⟨by simp, Nat.lt_succ_self _⟩, by simp,
      hm.1, mod_eq_of_eq_add_mul (k := 2) (by omega) hp0, Or.inl (leRfl rfl), by simp,
      hm.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) (lt_trans (Nat.lt_succ_self _) hb.2.2.2),
      Or.inr ⟨Nat.le_succ _, by simp⟩, by simp, trivial⟩

/-- Family F3: sexy primes `q = p + 6` for every odd `p ≥ 5` with `3 ∤ p` and `p ∉ {7, 11}`. -/
private lemma generic_family_f3 {p q : ℕ} (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    (hp7 : p ≠ 7) (hp11 : p ≠ 11) (hq : q = p + 6) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  by_cases hp_eq : p = 5
  · subst hp_eq; subst hq; exact counterexample_of_checkHoleList (s := 3) [2, 0, 1] rfl
  · have hpq : p < q := by rw [hq]; exact Nat.lt_add_of_pos_right (leRfl rfl)
    have hodd_q : q % 2 = 1 := by rw [hq, Nat.add_mod, hodd_p]
    have hd : q - p = 6 := by rw [hq, Nat.add_sub_cancel_left]
    have ht : (q - p) / 2 = 3 := by rw [hd]
    have hq3p : q < 3 * p := by omega
    have hp2 : 2 < p := lt_of_lt_of_le (leRfl rfl) hp5
    have hp1 : 1 < p := lt_trans (leRfl rfl) hp2
    have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp1
    by_cases hp4 : p % 4 = 1
    · exact generic_family_f0 hp5 hpq hq3p hp4 hodd_q (by rw [ht]) (by rw [ht]; omega)
    · set v := p / 12
      set r12 := p % 12
      have hdr12 : p = 12 * v + r12 ∧ r12 < 12 :=
        ⟨(Nat.div_add_mod p 12).symm, Nat.mod_lt p (leRfl rfl)⟩
      clear_value v r12
      have hcases : (p = 12 * v + 7 ∧ 1 ≤ v) ∨ (p = 12 * v + 11 ∧ 1 ≤ v) := by
        clear * - hp5 hodd_p hp3 hp7 hp11 hp_eq hp4 hdr12; omega
      clear hdr12
      rcases hcases with ⟨hp, hv⟩ | ⟨hp, hv⟩
      · have hm : 4 * v + 2 + 1 ≤ (p - 1) / 2 ∧ 3 * v + 2 + 1 ≤ (p - 1) / 2 ∧
            v + 1 ≤ (p - 1) / 2 ∧ 1 ≤ (p - 1) / 2 := by omega
        have hb : (q - 5) / 2 = 6 * v + 4 ∧ (p - 5) / 2 + 3 = 6 * v + 4 ∧
            (p + 5) / 2 = 6 * v + 6 ∧ 6 * v + 5 < p := by omega
        refine symHoleSpec_sound 5 hp5 hpq hq3p hodd_p hodd_q rfl (by rw [ht]; exact leRfl rfl)
          (by omega) [3 * v + 2, 0, 4 * v + 2, v, v] [2, 6 * v + 5, 6 * v + 4, 0, 1] rfl ?_
        rw [ht, hb.1, hb.2.1, hb.2.2.1, hd]
        exact ⟨hm.2.1, mod_eq_of_eq_add_mul (k := 2) (by omega) hp2, Or.inl (leRfl rfl), nofun,
          hm.2.2.2, mod_eq_of_eq_add_mul (k := 0) (by simp) hb.2.2.2,
          Or.inr ⟨Nat.le_succ _, Nat.lt_succ_self _⟩, by simp,
          hm.1, mod_eq_of_eq_add_mul (k := 2) (by omega) (lt_trans (Nat.lt_succ_self _) hb.2.2.2),
          Or.inr ⟨le_rfl, by simp⟩, by simp,
          hm.2.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hp0, Or.inl (leRfl rfl), by simp,
          hm.2.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hp1, Or.inl (leRfl rfl),
          by simp, trivial⟩
      · have hm : 4 * v + 3 + 1 ≤ (p - 1) / 2 ∧ v + 1 + 1 ≤ (p - 1) / 2 ∧
            1 ≤ (p - 1) / 2 := by omega
        have hb : (q - 7) / 2 = 6 * v + 5 ∧ (p - 7) / 2 + 3 = 6 * v + 5 ∧
            (p + 7) / 2 = 6 * v + 9 ∧ 6 * v + 8 < p := by omega
        refine symHoleSpec_sound 7 hp5 hpq hq3p hodd_p hodd_q rfl (by rw [ht]; exact leRfl rfl)
          (by omega) [v + 1, v + 1, v + 1, 0, 4 * v + 3, 4 * v + 3, 4 * v + 3]
          [0, 1, 2, 6 * v + 8, 6 * v + 5, 6 * v + 6, 6 * v + 7] rfl ?_
        rw [ht, hb.1, hb.2.1, hb.2.2.1, hd]
        exact ⟨hm.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hp0, Or.inl (leRfl rfl), nofun,
          hm.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hp1, Or.inl (leRfl rfl), by simp,
          hm.2.1, mod_eq_of_eq_add_mul (k := 1) (by omega) hp2, Or.inl (leRfl rfl), by simp,
          hm.2.2, mod_eq_of_eq_add_mul (k := 0) (by simp) hb.2.2.2,
          Or.inr ⟨by simp, Nat.lt_succ_self _⟩, by simp,
          hm.1, mod_eq_of_eq_add_mul (k := 2) (by omega) (lt_trans (by simp) hb.2.2.2),
          Or.inr ⟨le_rfl, by simp⟩, by simp,
          hm.1, mod_eq_of_eq_add_mul (k := 2) (by omega) (lt_trans (by simp) hb.2.2.2),
          Or.inr ⟨Nat.le_succ _, by simp⟩, by simp,
          hm.1, mod_eq_of_eq_add_mul (k := 2) (by omega) (lt_trans (Nat.lt_succ_self _) hb.2.2.2),
          Or.inr ⟨by simp, by simp⟩, by simp, trivial⟩

/-- Family F4: `2 * q = 3 * p - 1` (`p = 4m + 1, q = 6m + 1`) for every odd `p ≥ 13`. -/
private lemma generic_family_f4 {p q : ℕ} (hp13 : 13 ≤ p) (hodd_p : p % 2 = 1)
    (hodd_q : q % 2 = 1) (hq : 2 * q = 3 * p - 1) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  set m := (p - 1) / 4
  have hpm : p = 4 * m + 1 ∧ q = 6 * m + 1 ∧ 3 ≤ m ∧ 5 ≤ p ∧ p < q ∧ q < 3 * p := by omega
  clear_value m
  by_cases hmodd : m % 2 = 1
  · exact generic_family_f0 hpm.2.2.2.1 hpm.2.2.2.2.1 hpm.2.2.2.2.2 (by omega) hodd_q
      (by omega) (by omega)
  · have hmul : (m + 1) * (2 * m) = (m / 2) * p + 3 * m / 2 := by
      rw [show 2 * m = 4 * (m / 2) by omega, ← Nat.mul_assoc,
        show (m + 1) * 4 = p + 3 by omega, Nat.add_mul, Nat.mul_comm p (m / 2)]; omega
    exact two_piece_hole_counterexample (s := m + 1) (c := 0) (M := m + 1) (A₀ := 5 * m / 2)
      hpm.2.2.2.1 hpm.2.2.2.2.1 hpm.2.2.2.2.2 hodd_p hodd_q (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (fun idx h1 h2 => mod_eq_of_eq_add_mul (k := m / 2 + 1)
        (by rw [show q - p = 2 * m by omega, hmul, Nat.add_mul, one_mul]; omega) (by omega))

/-- Family F5: `2 * q = 3 * p - 5` (`p = 4m + 1, q = 6m - 1`) for every prime pair with `p ≥ 19`. -/
private lemma generic_family_f5 {p q : ℕ} (hp19 : 19 ≤ p) (hodd_p : p % 2 = 1)
    (hodd_q : q % 2 = 1) (h2q : 2 * q = 3 * p - 5) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hb0 : p % 4 = 1 ∧ 5 ≤ p ∧ p < q ∧ q < 3 * p := by omega
  by_cases hp8 : p % 8 = 1
  · exact generic_family_f0 hb0.2.1 hb0.2.2.1 hb0.2.2.2 hb0.1 hodd_q (by omega) (by omega)
  · set w := p / 8
    set r8 := p % 8
    have hdr8 : p = 8 * w + r8 ∧ r8 < 8 := ⟨(Nat.div_add_mod p 8).symm, Nat.mod_lt p (leRfl rfl)⟩
    clear_value w r8
    have hpw : p = 8 * w + 5 ∧ q = 12 * w + 5 ∧ 2 ≤ w := by
      clear * - hp19 hodd_q h2q hb0 hp8 hdr8; omega
    clear hdr8
    have hmul : (2 * w + 2) * (4 * w) = (w + 1) * p - (w + 1) * 5 := by
      rw [hpw.1, Nat.mul_add, Nat.add_sub_cancel,
        show 2 * w + 2 = (w + 1) * 2 by rw [Nat.add_mul, one_mul, Nat.mul_comm w 2],
        Nat.mul_assoc, ← Nat.mul_assoc 2 4 w]
    have hle : (w + 1) * 5 ≤ (w + 1) * p := Nat.mul_le_mul_left _ hb0.2.1
    exact two_piece_hole_counterexample (s := 2 * w + 5) (c := 4) (M := 2 * w + 2) (A₀ := 5 * w)
      hb0.2.1 hb0.2.2.1 hb0.2.2.2 hodd_p hodd_q (by omega) (by omega) (by omega) (by omega)
      (by omega)
      (fun idx h1 h2 => mod_eq_of_eq_add_mul (k := w + 1)
        (by rw [show q - p = 4 * w by omega, hmul]; omega) (by omega))

/-- Predicate naming the 22 small generic prime pairs (`p ≤ 83`) with table matchings. -/
private def isSmallGenericPair (p q : ℕ) : Prop :=
  (p = 11 ∧ q = 19) ∨ (p = 17 ∧ q = 29) ∨ (p = 19 ∧ q = 31) ∨ (p = 23 ∧ q = 31) ∨
  (p = 23 ∧ q = 37) ∨ (p = 29 ∧ q = 37) ∨ (p = 29 ∧ q = 41) ∨ (p = 31 ∧ q = 41) ∨
  (p = 31 ∧ q = 43) ∨ (p = 37 ∧ q = 61) ∨ (p = 41 ∧ q = 53) ∨
  (p = 43 ∧ q = 59) ∨ (p = 43 ∧ q = 61) ∨ (p = 43 ∧ q = 67) ∨ (p = 47 ∧ q = 67) ∨
  (p = 47 ∧ q = 73) ∨ (p = 53 ∧ q = 73) ∨ (p = 59 ∧ q = 67) ∨ (p = 67 ∧ q = 103) ∨
  (p = 71 ∧ q = 79) ∨ (p = 71 ∧ q = 109) ∨ (p = 83 ∧ q = 127)

/-- Explicit hole matchings for the 22 small generic pairs (`p ≤ 83`), verified by kernel `rfl`. -/
private lemma small_generic_pairs_upper {p q : ℕ} (h : isSmallGenericPair p q) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact counterexample_of_checkHoleList (s := 5) [2, 2, 2, 1, 0] rfl
  · exact counterexample_of_checkHoleList (s := 7) [2, 2, 2, 2, 2, 1, 0] rfl
  · exact counterexample_of_checkHoleList (s := 7) [1, 7, 3, 2, 5, 2, 2] rfl
  · exact counterexample_of_checkHoleList (s := 5) [0, 7, 1, 7, 1] rfl
  · exact counterexample_of_checkHoleList (s := 7) [1, 9, 7, 4, 2, 2, 2] rfl
  · exact counterexample_of_checkHoleList (s := 5) [2, 9, 7, 5, 12] rfl
  · exact counterexample_of_checkHoleList (s := 7) [1, 6, 1, 6, 1, 2, 3] rfl
  · exact counterexample_of_checkHoleList (s := 7) [11, 11, 6, 6, 1, 1, 1] rfl
  · exact counterexample_of_checkHoleList (s := 7) [0, 1, 1, 1, 1, 1, 1] rfl
  · exact counterexample_of_checkHoleList (s := 13)
      [1, 7, 3, 2, 5, 2, 5, 2, 5, 2, 5, 2, 2] rfl
  · exact counterexample_of_checkHoleList (s := 7) [5, 5, 5, 5, 5, 3, 1] rfl
  · exact counterexample_of_checkHoleList (s := 9) [4, 8, 1, 1, 4, 9, 1, 1, 1] rfl
  · exact counterexample_of_checkHoleList (s := 9) [1, 6, 6, 1, 1, 8, 3, 1, 3] rfl
  · exact counterexample_of_checkHoleList (s := 13)
      [1, 17, 1, 6, 7, 8, 4, 8, 6, 4, 4, 4, 2] rfl
  · exact counterexample_of_checkHoleList (s := 11) [6, 7, 8, 8, 1, 1, 3, 3, 8, 8, 3] rfl
  · exact counterexample_of_checkHoleList (s := 13)
      [8, 1, 1, 6, 10, 15, 8, 6, 6, 6, 6, 4, 2] rfl
  · exact counterexample_of_checkHoleList (s := 11)
      [0, 9, 4, 1, 4, 1, 1, 1, 1, 14, 1] rfl
  · exact counterexample_of_checkHoleList (s := 5) [11, 11, 11, 7, 3] rfl
  · exact counterexample_of_checkHoleList (s := 19)
      [3, 10, 10, 1, 1, 8, 10, 14, 12, 10, 10, 10, 10, 8, 6, 6, 7, 6, 4] rfl
  · exact counterexample_of_checkHoleList (s := 5) [0, 22, 4, 22, 4] rfl
  · exact counterexample_of_checkHoleList (s := 19)
      [3, 3, 10, 1, 10, 10, 8, 14, 12, 12, 12, 10, 10, 8, 8, 8, 6, 6, 4] rfl
  · exact counterexample_of_checkHoleList (s := 23)
      [1, 3, 1, 3, 1, 1, 14, 1, 10, 13, 12, 8, 14, 12, 10, 8, 25, 10, 8, 6, 10, 6,
        4] rfl

private lemma prime_mul_mod_inj {p a x y : ℕ} (hp : p.Prime) (ha : a % p ≠ 0)
    (hx : x < p) (hy : y < p) (h : (a * x) % p = (a * y) % p) : x = y := by
  have hpa : ¬ p ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  by_cases hle : x ≤ y
  · have hdvd : p ∣ a * (y - x) := by
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod (a * x) p
      have h2 := Nat.div_add_mod (a * y) p
      have : a * y - a * x = p * (a * y / p - a * x / p) := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, this⟩
    rcases hp.dvd_mul.1 hdvd with hda | hdyx
    · exact absurd hda hpa
    · rcases hdyx with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.mul_zero] at hk; omega
      · have := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk0); omega
  · have hdvd : p ∣ a * (x - y) := by
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod (a * x) p
      have h2 := Nat.div_add_mod (a * y) p
      have : a * x - a * y = p * (a * x / p - a * y / p) := by
        rw [Nat.mul_sub]; omega
      exact ⟨_, this⟩
    rcases hp.dvd_mul.1 hdvd with hda | hdxy
    · exact absurd hda hpa
    · rcases hdxy with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.mul_zero] at hk; omega
      · have := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk0); omega

private lemma prime_mul_mod_surj {p a r : ℕ} (hp : p.Prime) (ha : a % p ≠ 0) (hr : r < p) :
    ∃ x < p, (a * x) % p = r := by
  have hinj : Set.InjOn (fun x => (a * x) % p) (Finset.range p : Set ℕ) := fun x hx y hy h =>
    prime_mul_mod_inj hp ha (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) h
  have hsub : (Finset.range p).image (fun x => (a * x) % p) ⊆ Finset.range p := fun y hy => by
    rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩
    exact Finset.mem_range.2 (Nat.mod_lt _ hp.pos)
  have heq : (Finset.range p).image (fun x => (a * x) % p) = Finset.range p :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn hinj])
  rcases Finset.mem_image.1 (heq ▸ Finset.mem_range.2 hr) with ⟨x, hx, hxr⟩
  exact ⟨x, Finset.mem_range.1 hx, hxr⟩

/-- Elementary minimal containing arc on the cycle `ℤ_p`: if `A, C ⊆ Finset.range p` are nonempty
and satisfy `(a + c) % p ≥ h` for all `a ∈ A, c ∈ C` where `h = (p + 1) / 2` (with `p ≥ 5` odd),
then there exist `1 ≤ L_A`, `1 ≤ L_C` with `L_A + L_C = h` and starts `a₀, c₀ < p` such that
every `a ∈ A` equals `(a₀ + u) % p` for some `u < L_A` and every `c ∈ C` equals `(c₀ + v) % p`
for some `v < L_C`. -/
private lemma circle_sumset_arc_cover {p : ℕ} (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    {A C : Finset ℕ} (hA : A ⊆ Finset.range p) (hC : C ⊆ Finset.range p)
    (hAne : A.Nonempty) (hCne : C.Nonempty)
    (havoid : ∀ a ∈ A, ∀ c ∈ C, (p + 1) / 2 ≤ (a + c) % p) :
    ∃ a₀ < p, ∃ c₀ < p, ∃ LA LC : ℕ, 1 ≤ LA ∧ 1 ≤ LC ∧ LA + LC = (p + 1) / 2 ∧
      (∀ a ∈ A, ∃ u < LA, a = (a₀ + u) % p) ∧
      (∀ c ∈ C, ∃ v < LC, c = (c₀ + v) % p) := by
  set h := (p + 1) / 2 with hs_48
  rcases hCne with ⟨c₁, hc₁⟩
  have hc₁p : c₁ < p := Finset.mem_range.1 (hC hc₁)
  let A' := A.image (fun a => (a + c₁) % p)
  have hA'ne : A'.Nonempty := hAne.image _
  have hA'_bounds : ∀ x ∈ A', h ≤ x ∧ x < p := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    exact ⟨havoid a ha c₁ hc₁, Nat.mod_lt _ (by omega)⟩
  let xmin := A'.min' hA'ne
  let xmax := A'.max' hA'ne
  have hmin_b := hA'_bounds xmin (Finset.min'_mem A' hA'ne)
  have hmax_b := hA'_bounds xmax (Finset.max'_mem A' hA'ne)
  have hmin_le : xmin ≤ xmax := Finset.min'_le A' xmax (Finset.max'_mem A' hA'ne)
  set LA := xmax - xmin + 1 with hs_49
  have hLA_b : 1 ≤ LA ∧ LA ≤ h - 1 := (by omega)
  set LC := h - LA with hs_50
  let a₀ := (xmin + p - c₁) % p
  let c₀ := (c₁ + p + h - xmin) % p
  refine ⟨a₀, Nat.mod_lt _ (by omega), c₀, Nat.mod_lt _ (by omega), LA, LC,
    hLA_b.1, by omega, by omega, ?_, ?_⟩
  · intro a ha
    have hap : a < p := Finset.mem_range.1 (hA ha)
    let x := (a + c₁) % p
    have hxA' : x ∈ A' := Finset.mem_image.2 ⟨a, ha, rfl⟩
    have hxlo : xmin ≤ x := Finset.min'_le A' x hxA'
    have hxhi : x ≤ xmax := Finset.le_max' A' x hxA'
    refine ⟨x - xmin, by omega, ?_⟩
    rw [Nat.add_mod a₀, Nat.mod_mod, ← Nat.add_mod]
    have hsum : xmin + p - c₁ + (x - xmin) = x + p - c₁ := by omega
    rw [hsum]
    have hxc : (x + p - c₁) % p = a := by
      have : a + c₁ < 2 * p := by omega
      by_cases hlt : a + c₁ < p
      · have hx_eq : x = a + c₁ := Nat.mod_eq_of_lt hlt
        rw [hx_eq, show a + c₁ + p - c₁ = a + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hap]
      · have hx_eq : x = a + c₁ - p := by
          dsimp only [x]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hx_eq, show a + c₁ - p + p - c₁ = a by omega, Nat.mod_eq_of_lt hap]
    exact hxc.symm
  · intro c hc
    have hcp : c < p := Finset.mem_range.1 (hC hc)
    rcases Finset.mem_image.1 (Finset.min'_mem A' hA'ne) with ⟨amin, hamin, hamin_eq⟩
    rcases Finset.mem_image.1 (Finset.max'_mem A' hA'ne) with ⟨amax, hamax, hamax_eq⟩
    have hamin_p : amin < p := Finset.mem_range.1 (hA hamin)
    have hamax_p : amax < p := Finset.mem_range.1 (hA hamax)
    have h1 : h ≤ (amin + c) % p := havoid amin hamin c hc
    have h2 : h ≤ (amax + c) % p := havoid amax hamax c hc
    let d := (c + p - c₁) % p
    have hdp : d < p := Nat.mod_lt _ (lt_of_lt_of_le (leRfl rfl) hp5)
    have hccp : c₁ + (c + p - c₁) = c + p := by clear * - hc₁p; omega
    have hmod_shift : ∀ a x : ℕ, a < p → (a + c₁) % p = x → (a + c) % p = (x + d) % p := by
      intro a x _ hax
      have hcd : (c₁ + d) % p = c := by
        rw [Nat.add_mod c₁, Nat.mod_mod, ← Nat.add_mod, hccp,
          Nat.add_mod_right, Nat.mod_eq_of_lt hcp]
      rw [← hcd, Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
        Nat.add_mod (a + c₁), hax, Nat.add_mod_mod]
    rw [hmod_shift amin xmin hamin_p hamin_eq] at h1
    rw [hmod_shift amax xmax hamax_p hamax_eq] at h2
    have hd_range : d < p - xmax ∨ p + h - xmin ≤ d := by
      by_contra hmid
      clear_value d xmin xmax h
      by_cases hle : d < p - xmin
      · rw [Nat.mod_eq_sub_mod (by clear * - hmid hmax_b; omega),
          Nat.mod_eq_of_lt (by clear * - hdp hmax_b hmid; omega)] at h2
        clear * - h2 hle hmin_b hmax_b hs_48; omega
      · rw [Nat.mod_eq_sub_mod (by clear * - hle hmin_b; omega),
          Nat.mod_eq_of_lt (by clear * - hmid hmin_b; omega)] at h1
        clear * - h1 hmid hmin_b hs_48; omega
    rcases hd_range with hd1 | hd2
    · refine ⟨d + (xmin - h), by
        clear_value d xmin xmax h LA LC
        clear * - hd1 hmin_b hmax_b hmin_le hs_48 hs_49 hs_50 hodd; omega, ?_⟩
      rw [Nat.add_mod c₀, Nat.mod_mod, ← Nat.add_mod,
        show c₁ + p + h - xmin + (d + (xmin - h)) = (c₁ + d) + p by
          clear_value d xmin h; clear * - hmin_b; omega,
        Nat.add_mod_right, Nat.add_mod c₁, Nat.mod_mod, ← Nat.add_mod,
        hccp, Nat.add_mod_right, Nat.mod_eq_of_lt hcp]
    · refine ⟨d - (p + h - xmin), by
        clear_value d xmin xmax h LA LC
        clear * - hd2 hdp hmin_b hmax_b hmin_le hs_48 hs_49 hs_50 hodd; omega, ?_⟩
      rw [Nat.add_mod c₀, Nat.mod_mod, ← Nat.add_mod,
        show c₁ + p + h - xmin + (d - (p + h - xmin)) = c₁ + d by
          clear_value d xmin h; clear * - hd2 hmin_b; omega,
        Nat.add_mod c₁, Nat.mod_mod, ← Nat.add_mod,
        hccp, Nat.add_mod_right, Nat.mod_eq_of_lt hcp]

private lemma sub_neg_mod_add_cancel {p j₀ idx j : ℕ} (hp : 0 < p) (hidx : idx < p)
    (hj : j = j₀ + idx) :
    (p - j₀ % p + p - (p - j % p) % p) % p = idx := by
  set a := j₀ % p
  set b := j % p
  have ha : a < p := Nat.mod_lt _ hp
  have hb : b < p := Nat.mod_lt _ hp
  have hjp : b = (a + idx) % p := by
    dsimp only [a, b]; rw [hj, Nat.add_mod, Nat.mod_eq_of_lt hidx]
  have hab : (a + idx < p ∧ b = a + idx) ∨ (p ≤ a + idx ∧ b = a + idx - p) := by
    by_cases hlt : a + idx < p
    · exact Or.inl ⟨hlt, hjp.trans (Nat.mod_eq_of_lt hlt)⟩
    · refine Or.inr ⟨by omega, hjp.trans ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases hzb : b = 0
  · rw [hzb, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right]
    rcases hab with ⟨_, h1⟩ | ⟨_, h1⟩
    · rw [show a = 0 by omega, Nat.sub_zero, Nat.mod_self]; omega
    · rw [show p - a = idx by omega, Nat.mod_eq_of_lt hidx]
  · rw [Nat.mod_eq_of_lt (show p - b < p by omega),
      show p - a + p - (p - b) = b + p - a by omega]
    rcases hab with ⟨_, h1⟩ | ⟨_, h1⟩
    · rw [show b + p - a = idx + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    · rw [show b + p - a = idx by omega, Nat.mod_eq_of_lt hidx]

private lemma neg_ap_mod_eq {p d y₀ v : ℕ} (hp : 0 < p) (hd : d ≤ p) :
    (p - (y₀ + v * d) % p) % p = (p - y₀ % p + v * (p - d)) % p := by
  set r := (y₀ + v * d) % p
  set z := (p - y₀ % p + v * (p - d)) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hz : z < p := Nat.mod_lt _ hp
  have hy : y₀ % p < p := Nat.mod_lt _ hp
  have hsum : (r + z) % p = 0 := by
    dsimp only [r, z]
    rw [← Nat.add_mod,
      show y₀ + v * d + (p - y₀ % p + v * (p - d)) = y₀ + (p - y₀ % p) + v * p by
        have : v * d + v * (p - d) = v * p := by rw [← Nat.mul_add, show d + (p - d) = p by omega]
        omega,
      Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod,
      ← Nat.mod_add_mod, show y₀ % p + (p - y₀ % p) = p by omega, Nat.mod_self]
  by_cases hr0 : r = 0
  · rw [hr0, Nat.sub_zero, Nat.mod_self]
    rw [hr0, zero_add, Nat.mod_eq_of_lt hz] at hsum; exact hsum.symm
  · rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : r + z < p
    · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega

private lemma neg_shift_ap_mod_eq {p a d y₀ v : ℕ} (hp : 0 < p) (ha : a < p) (hd : d ≤ p) :
    (p - a + p - (y₀ + v * d) % p) % p = (p - a + p - y₀ % p + v * (p - d)) % p := by
  set r := (y₀ + v * d) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hy : y₀ % p < p := Nat.mod_lt _ hp
  have hneg : (p - r) % p = (p - y₀ % p + v * (p - d)) % p := neg_ap_mod_eq hp hd
  rw [show p - a + p - y₀ % p + v * (p - d) = (p - a) + (p - y₀ % p + v * (p - d)) by omega,
    Nat.add_mod (p - a), ← hneg, ← Nat.add_mod]
  by_cases hr0 : r = 0
  · rw [hr0, Nat.sub_zero, Nat.sub_zero]
  · rw [show p - a + p - r = p - a + (p - r) by omega]

private lemma mod_arc_iff_sub {p a₀ w r : ℕ} (hp : 0 < p) (haw : a₀ + w ≤ p) (hr : r < p) :
    (a₀ ≤ r ∧ r < a₀ + w) ↔ (r + p - a₀ % p) % p < w := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · rw [Nat.mod_eq_of_lt (show a₀ < p by omega)]
    by_cases hge : a₀ ≤ r
    · rw [show r + p - a₀ = (r - a₀) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (show r + p - a₀ < p by omega)]; omega

/-- Clean Hall + `ℤ_p` arc-sum sufficiency criterion for the generic two-block upper bound: if for
every `x₀, y₀ < p` and `1 ≤ LA, 1 ≤ LC` with `LA + LC = (p + 1) / 2`, the step-`(q - p)` arithmetic
progressions of lengths `LA` and `LC` intersect `E_p` and `(-E_q) mod p` in strictly fewer than `s`
elements combined, then Hall's marriage theorem yields an admissible hole set `H ⊆ [2, d - 2]`. -/
private lemma generic_upper_of_ap_sum_lt {p q s : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq3p : q < 3 * p)
    (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs3 : 3 ≤ s) (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    (hap : ∀ x₀ < p, ∀ y₀ < p, ∀ LA LC : ℕ,
      1 ≤ LA → 1 ≤ LC → LA + LC = (p + 1) / 2 →
        let t := (q - p) / 2
        let d := q - p
        (((Finset.range LA).filter (fun u =>
          let r := (x₀ + u * d) % p
          r < t ∨ ((p - s) / 2 + t ≤ r ∧ r < (p + s) / 2))).card +
        ((Finset.range LC).filter (fun v =>
          let r := (y₀ + v * d) % p
          (p - (q - s) / 2 % p + p - r) % p < s)).card < s)) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hodd_p : p % 2 = 1 := prime_odd_of_ge hp (le_trans (leRfl rfl) hp5)
  have hsp : s ≤ p - 2 := by omega
  have hq_mod_ne : q % p ≠ 0 := by
    have : q = p + (q - p) := by omega
    by_cases hlt : q < 2 * p
    · rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show q = 2 * p + (q - 2 * p) by omega, Nat.add_mod, Nat.mul_mod_left, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
  let t := (q - p) / 2
  let isEp : ℕ → Prop := fun i => i < t ∨ ((p - s) / 2 + t ≤ i ∧ i < (p + s) / 2)
  let Ep := (Finset.range p).filter isEp
  let Eq := iccNat ((q - s) / 2) ((q + s) / 2 - 1)
  let jtop := (q + s) / 2 - 1
  let h := (p + 1) / 2
  have hcEq : Eq.card = s := by
    dsimp only [Eq]; rw [card_iccNat]; clear * - hp5 hpq hodd_q hodd_s hs3 hs_hi; omega
  have hcEp : Ep.card = s := by
    have hb : 1 ≤ t ∧ t ≤ s ∧ (p - s) / 2 + s = (p + s) / 2 ∧ (p + s) / 2 ≤ p := by
      clear * - hp5 hpq hodd_p hodd_q hodd_s hs3 hsp hs_lo; omega
    have hsp' : Ep = iccNat 0 (t - 1) ∪ iccNat ((p - s) / 2 + t) ((p + s) / 2 - 1) := by
      ext i; simp only [Ep, isEp, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
        mem_iccNat]
      generalize (p - s) / 2 = ps1 at hb ⊢; generalize (p + s) / 2 = ps2 at hb ⊢
      generalize t = t₀ at hb ⊢; clear * - hb; omega
    rw [hsp', Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun i h1 h2 => by
      rw [mem_iccNat] at h1 h2; generalize t = t₀ at h1 h2 hb; clear * - h1 h2 hb; omega)),
      card_iccNat, card_iccNat]
    generalize (p - s) / 2 = ps1 at hb ⊢; generalize (p + s) / 2 = ps2 at hb ⊢
    generalize t = t₀ at hb ⊢; clear * - hb; omega
  have hj_idx : ∀ idx < s, (q - s) / 2 + idx ∈ Eq := fun idx hidx =>
    mem_iccNat.2 (by clear * - hidx hp5 hpq hodd_q hodd_s hs3 hs_hi; omega)
  let adj : ℕ → Finset ℕ := fun j =>
    Ep.filter (fun i => ∃ m < h, ¬ (j = jtop ∧ m = (p - 1) / 2) ∧ (m * q + j) % p = i)
  have hhall : ∀ S ⊆ Eq, S.card ≤ (S.biUnion adj).card := by
    intro S hS
    by_contra hfail
    let N := S.biUnion adj
    have hNS_lt : N.card < S.card := Nat.lt_of_not_ge hfail
    have hS_pos : 1 ≤ S.card := Nat.pos_of_ne_zero (fun h0 => by clear * - h0 hNS_lt; omega)
    have hN_sub : N ⊆ Ep := fun i hi => by
      rcases Finset.mem_biUnion.1 hi with ⟨j, _, hji⟩
      exact (Finset.mem_filter.1 hji).1
    let T := Ep \ N
    have hT_card : T.card = s - N.card := by
      rw [Finset.card_sdiff_of_subset hN_sub, hcEp]
    have hno_edge : ∀ j ∈ S, ∀ i ∈ T, ∀ m < h,
        ¬ (j = jtop ∧ m = (p - 1) / 2) → (m * q + j) % p ≠ i := by
      intro j hj i hi m hm hnot heq
      have hiN : i ∈ N := Finset.mem_biUnion.2 ⟨j, hj,
        Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, m, hm, hnot, heq⟩⟩
      exact (Finset.mem_sdiff.1 hi).2 hiN
    have hS_le : S.card ≤ s := hcEq ▸ Finset.card_le_card hS
    have hex_pair : ∃ S₁ ⊆ Eq, ∃ T₁ ⊆ Ep, S₁.Nonempty ∧ T₁.Nonempty ∧
        s ≤ S₁.card + T₁.card ∧
        ∀ j ∈ S₁, ∀ i ∈ T₁, ∀ m < h, (m * q + j) % p ≠ i := by
      by_cases hjS : jtop ∈ S
      · by_cases hS1 : S.card = 1
        · have hSeq : S = {jtop} := by
            rcases Finset.card_eq_one.1 hS1 with ⟨x, hx⟩
            have := Finset.mem_singleton.1 (hx ▸ hjS); subst this; exact hx
          let ibad := (((p - 1) / 2) * q + jtop) % p
          have hTc : T.card = s := by clear * - hT_card hNS_lt hS1; omega
          have hTe : s - 1 ≤ (T.erase ibad).card := by
            by_cases hm : ibad ∈ T
            · rw [Finset.card_erase_of_mem hm, hTc]
            · rw [Finset.erase_eq_of_notMem hm, hTc]; exact Nat.sub_le s 1
          exact ⟨{jtop}, hSeq ▸ hS, T.erase ibad,
            (Finset.erase_subset _ _).trans Finset.sdiff_subset, Finset.singleton_nonempty _,
            Finset.card_pos.1 (by clear * - hTe hs3; omega),
            by rw [Finset.card_singleton]; clear * - hTe hs3; omega,
            fun j hj i hi m hm heq => by
              rw [Finset.mem_singleton] at hj; subst hj
              rcases Finset.mem_erase.1 hi with ⟨hine, hiT⟩
              by_cases hmeq : m = (p - 1) / 2
              · subst hmeq; exact hine heq.symm
              · exact hno_edge jtop hjS i hiT m hm (fun h' => hmeq h'.2) heq⟩
        · have hS'pos : 1 ≤ (S.erase jtop).card := by
            rw [Finset.card_erase_of_mem hjS]; clear * - hS_pos hS1; omega
          have hTpos : 1 ≤ T.card := by clear * - hT_card hNS_lt hS_le; omega
          exact ⟨S.erase jtop, (Finset.erase_subset _ _).trans hS, T, Finset.sdiff_subset,
            Finset.card_pos.1 hS'pos, Finset.card_pos.1 hTpos,
            by rw [Finset.card_erase_of_mem hjS]; clear * - hT_card hNS_lt hS_le; omega,
            fun j hj i hi m hm => hno_edge j (Finset.mem_of_mem_erase hj) i hi m hm
              (fun h' => (Finset.ne_of_mem_erase hj) h'.1)⟩
      · have hTpos : 1 ≤ T.card := by clear * - hT_card hNS_lt hS_le; omega
        exact ⟨S, hS, T, Finset.sdiff_subset, Finset.card_pos.1 hS_pos, Finset.card_pos.1 hTpos,
          by clear * - hT_card hNS_lt hS_le; omega,
          fun j hj i hi m hm => hno_edge j hj i hi m hm (fun h' => hjS (h'.1 ▸ hj))⟩
    rcases hex_pair with ⟨S₁, hS₁, T₁, hT₁, hS₁ne, hT₁ne, hsum_ge, hforb⟩
    rcases prime_mul_mod_surj hp hq_mod_ne hp.one_lt with ⟨qinv, hqinv_lt, hqinv⟩
    have hqinv_ne : qinv % p ≠ 0 := by
      intro h0
      rw [Nat.mod_eq_of_lt hqinv_lt] at h0; subst h0; simp at hqinv
    have hq_qinv : ∀ x < p, (q * ((qinv * x) % p)) % p = x := by
      intro x hx
      rw [Nat.mul_mod q, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (q * qinv), hqinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    let Aset := T₁.image (fun i => (qinv * i) % p)
    let Cset := S₁.image (fun j => (qinv * ((p - j % p) % p)) % p)
    have hA_card : Aset.card = T₁.card := Finset.card_image_of_injOn (fun i₁ h1 i₂ h2 heq =>
      prime_mul_mod_inj hp hqinv_ne (Finset.mem_range.1 (Finset.mem_filter.1 (hT₁ h1)).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 (hT₁ h2)).1) heq)
    have hC_card : Cset.card = S₁.card := Finset.card_image_of_injOn (fun j₁ h1 j₂ h2 heq => by
      have hm := prime_mul_mod_inj hp hqinv_ne (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos) heq
      have hj1 := mem_iccNat.1 (hS₁ h1)
      have hj2 := mem_iccNat.1 (hS₁ h2)
      have hmod_eq : j₁ % p = j₂ % p := by
        have h1lt : j₁ % p < p := Nat.mod_lt _ hp.pos
        have h2lt : j₂ % p < p := Nat.mod_lt _ hp.pos
        set r₁ := j₁ % p; set r₂ := j₂ % p
        change (p - r₁) % p = (p - r₂) % p at hm
        clear * - hm h1lt h2lt
        by_cases hz1 : r₁ = 0 <;> by_cases hz2 : r₂ = 0
        · exact hz1.trans hz2.symm
        · rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
        · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
      have hjb_near : j₁ < j₂ + p ∧ j₂ < j₁ + p := by
        clear * - hj1 hj2 hsp hp5 hpq hodd_q hodd_s hs3 hs_hi; omega
      have hd1 := Nat.div_add_mod j₁ p
      have hd2 := Nat.div_add_mod j₂ p
      have hqeq : j₁ / p = j₂ / p := by
        by_contra hne
        by_cases hlt : j₁ / p < j₂ / p
        · have hm1 := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at hm1; clear * - hm1 hd1 hd2 hmod_eq hjb_near; omega
        · have hm1 := Nat.mul_le_mul_left p
            (Nat.succ_le_of_lt (show j₂ / p < j₁ / p by clear * - hne hlt; omega))
          rw [Nat.mul_succ] at hm1; clear * - hm1 hd1 hd2 hmod_eq hjb_near; omega
      rw [hqeq, hmod_eq] at hd1; exact hd1.symm.trans hd2)
    have havoid : ∀ a ∈ Aset, ∀ c ∈ Cset, h ≤ (a + c) % p := by
      intro a ha c hc
      rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.1 hc with ⟨j, hj, rfl⟩
      by_contra hlt
      let m := ((qinv * i) % p + (qinv * ((p - j % p) % p)) % p) % p
      have hmh : m < h := Nat.lt_of_not_ge hlt
      apply hforb j hj i hi m hmh
      have hip : i < p := Finset.mem_range.1 (Finset.mem_filter.1 (hT₁ hi)).1
      have hmq : (m * q) % p = (i + (p - j % p) % p) % p := by
        rw [Nat.mul_comm m q, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add,
          Nat.add_mod, hq_qinv i hip, hq_qinv _ (Nat.mod_lt _ hp.pos)]
      rw [Nat.add_mod, hmq, Nat.mod_add_mod, Nat.add_assoc,
        show (p - j % p) % p + j % p = if j % p = 0 then 0 else p by
          have := Nat.mod_lt j hp.pos
          split_ifs with hz
          · rw [hz, Nat.sub_zero, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)]; omega]
      split_ifs
      · rw [add_zero, Nat.mod_eq_of_lt hip]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hip]
    rcases circle_sumset_arc_cover hp5 hodd_p
      (fun a ha => by
        rcases Finset.mem_image.1 ha with ⟨_, _, rfl⟩
        exact Finset.mem_range.2 (Nat.mod_lt _ hp.pos))
      (fun c hc => by
        rcases Finset.mem_image.1 hc with ⟨_, _, rfl⟩
        exact Finset.mem_range.2 (Nat.mod_lt _ hp.pos))
      (hT₁ne.image _) (hS₁ne.image _) havoid
      with ⟨a₀, _, c₀, _, LA, LC, hLA1, hLC1, hLsum, hAcov, hCcov⟩
    set d := q - p with hs_54
    have hqd : ∀ u : ℕ, (u * q) % p = (u * d) % p := by
      intro u
      simpa only [add_zero] using mul_add_mod_of_sub (p := p) (q := q) (by omega) u 0
    let x₀ := (a₀ * q) % p
    let y₀ := (c₀ * q) % p
    let FA := (Finset.range LA).filter (fun u => isEp ((x₀ + u * d) % p))
    let FC := (Finset.range LC).filter (fun v =>
      (p - (q - s) / 2 % p + p - (y₀ + v * d) % p) % p < s)
    have hA_le : T₁.card ≤ FA.card := by
      rw [← hA_card]
      have hsub : Aset ⊆ FA.image (fun u => (a₀ + u) % p) := by
        intro a ha
        rcases hAcov a ha with ⟨u, hu, ha_eq⟩
        refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, ?_⟩, ha_eq.symm⟩
        rcases Finset.mem_image.1 ha with ⟨i, hi, hai⟩
        have hip : i < p := Finset.mem_range.1 (Finset.mem_filter.1 (hT₁ hi)).1
        have hi_eq : (x₀ + u * d) % p = i := by
          dsimp only [x₀]; rw [Nat.add_mod, ← hqd u, Nat.mod_mod,
            ← Nat.add_mod, ← Nat.add_mul, Nat.mul_comm _ q, Nat.mul_mod q, ← ha_eq, ← hai,
            Nat.mod_mul_mod, hq_qinv i hip]
        rw [hi_eq]
        exact (Finset.mem_filter.1 (hT₁ hi)).2
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hC_le : S₁.card ≤ FC.card := by
      rw [← hC_card]
      have hsub : Cset ⊆ FC.image (fun v => (c₀ + v) % p) := by
        intro c hc
        rcases hCcov c hc with ⟨v, hv, hc_eq⟩
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, ?_⟩, hc_eq.symm⟩
        rcases Finset.mem_image.1 hc with ⟨j, hj, hcj⟩
        have hjb := mem_iccNat.1 (hS₁ hj)
        have hr_eq : (y₀ + v * d) % p = (p - j % p) % p := by
          dsimp only [y₀]; rw [Nat.add_mod, ← hqd v, Nat.mod_mod,
            ← Nat.add_mod, ← Nat.add_mul, Nat.mul_comm _ q, Nat.mul_mod q, ← hc_eq, ← hcj,
            Nat.mod_mul_mod, hq_qinv _ (Nat.mod_lt _ hp.pos)]
        rw [hr_eq]
        set idx := j - (q - s) / 2 with hs_55
        have hidx : idx < s := by clear * - hjb hs_55 hodd_q hodd_s hs3 hs_hi; omega
        have hj_eq : j = (q - s) / 2 + idx := (Nat.add_sub_of_le hjb.1).symm
        rw [sub_neg_mod_add_cancel hp.pos (by clear * - hidx hsp hp5; omega) hj_eq]
        exact hidx
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hlt := hap x₀ (Nat.mod_lt _ hp.pos) y₀ (Nat.mod_lt _ hp.pos) LA LC hLA1 hLC1 hLsum
    dsimp only at hlt
    change FA.card + FC.card < s at hlt
    clear * - hlt hA_le hC_le hsum_ge; omega
  have hhall' : ∀ S : Finset {x // x ∈ Eq},
      S.card ≤ (S.biUnion (fun j => adj j.1)).card := fun S => by
    have h1 := hhall (S.image Subtype.val)
      (fun x hx => by rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩; exact j.2)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
    refine h1.trans (Finset.card_le_card (fun x hx => ?_))
    rcases Finset.mem_biUnion.1 hx with ⟨y, hy, hxy⟩
    rcases Finset.mem_image.1 hy with ⟨j, hj, rfl⟩
    exact Finset.mem_biUnion.2 ⟨j, hj, hxy⟩
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun j : {x // x ∈ Eq} => adj j.1)).1 hhall' with ⟨f, hfinj, hfmem⟩
  have hchoice : ∀ j : Eq, ∃ m < h, ¬ (j.1 = jtop ∧ m = (p - 1) / 2) ∧ (m * q + j.1) % p = f j :=
    fun j => (Finset.mem_filter.1 (hfmem j)).2
  let mf : ℕ → ℕ := fun idx =>
    if hidx : idx < s then
      Classical.choose (hchoice ⟨(q - s) / 2 + idx, hj_idx idx hidx⟩)
    else 0
  have hmf_spec : ∀ idx (hidx : idx < s),
      mf idx < h ∧ ¬ ((q - s) / 2 + idx = jtop ∧ mf idx = (p - 1) / 2) ∧
        (mf idx * q + ((q - s) / 2 + idx)) % p =
          f ⟨(q - s) / 2 + idx, hj_idx idx hidx⟩ := by
    intro idx hidx
    simp only [mf, hidx, ↓reduceDIte]
    exact Classical.choose_spec (hchoice ⟨(q - s) / 2 + idx, hj_idx idx hidx⟩)
  refine indexed_hole_counterexample hp5 hpq hq3p hodd_p hodd_q hodd_s hs_lo hs_hi mf
    (fun idx hidx => ?_) (fun idx hidx => ?_) (fun i₁ h1 i₂ h2 hm => ?_)
  · rcases hmf_spec idx hidx with ⟨hm1, hm2, _⟩
    have hm_le : mf idx ≤ (p - 1) / 2 := by
      dsimp only [h] at hm1; generalize mf idx = mv at hm1 ⊢; clear * - hm1 hodd_p hp5; omega
    refine ⟨by clear * - hs3 hs_hi; omega, ?_⟩
    by_cases hlast : (q - s) / 2 + idx = jtop
    · exact hole_upper_of_le hodd_p hodd_q hodd_s hm_le (Or.inr
        ⟨Nat.lt_of_le_of_ne hm_le (fun e => hm2 ⟨hlast, e⟩),
         by clear * - hidx hs3 hs_hi hodd_q hodd_s; omega⟩)
    · exact hole_upper_of_le hodd_p hodd_q hodd_s hm_le (Or.inl
        (by dsimp only [jtop] at hlast; clear * - hidx hlast hs3 hs_hi hodd_q hodd_s; omega))
  · dsimp only
    rw [(hmf_spec idx hidx).2.2]
    exact (Finset.mem_filter.1 (Finset.mem_filter.1
      (hfmem ⟨(q - s) / 2 + idx, hj_idx idx hidx⟩)).1).2
  · rw [(hmf_spec i₁ h1).2.2, (hmf_spec i₂ h2).2.2] at hm
    have := congrArg Subtype.val (hfinj hm)
    dsimp only at this; omega

/-- Shift-invariance helper: `((x₀ + u * δ) % p + c) % p < w` counts hits of a step-`δ` AP in any
cyclic arc of length `w` mod `p`, bounded above by `apUb p δ L w` (and `L`, and `w`). -/
private def apUb (p δ L w : ℕ) : ℕ :=
  if L = 0 ∨ w = 0 then 0
  else
    let K := (w - 1) / δ + 1
    let S := δ * (L - 1) + (w - 1)
    min L (min w ((S / p) * K + min K ((S % p) / δ + 1)))

private lemma ap_arc_card_le {p δ L w : ℕ} (hp : p.Prime) (hδ : 1 ≤ δ) (hδp : δ < p)
    (hLp : L ≤ p) (x₀ : ℕ) :
    ((Finset.range L).filter (fun u => (x₀ + u * δ) % p < w)).card ≤ apUb p δ L w := by
  have hpos : 0 < p := hp.pos
  by_cases hLw : L = 0 ∨ w = 0
  · simp only [apUb, hLw, ↓reduceIte]
    rcases hLw with rfl | rfl <;> simp
  · simp only [apUb, hLw, ↓reduceIte, le_min_iff]
    have hL1 : 1 ≤ L := by omega
    have hw1 : 1 ≤ w := by omega
    let F := (Finset.range L).filter (fun u => (x₀ + u * δ) % p < w)
    have hFL : F.card ≤ L :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
    refine ⟨hFL, ?_, ?_⟩
    · have hinj : Set.InjOn (fun u => (x₀ + u * δ) % p) (F : Set ℕ) := by
        intro u₁ h1 u₂ h2 heq
        have hu1 : u₁ < p := (Finset.mem_range.1 (Finset.mem_filter.1 h1).1).trans_le hLp
        have hu2 : u₂ < p := (Finset.mem_range.1 (Finset.mem_filter.1 h2).1).trans_le hLp
        have hmul_eq : (δ * u₁) % p = (δ * u₂) % p := by
          rw [Nat.mul_comm δ u₁, Nat.mul_comm δ u₂]
          have h1' : (x₀ % p + (u₁ * δ) % p) % p = (x₀ % p + (u₂ * δ) % p) % p := by
            rwa [← Nat.add_mod, ← Nat.add_mod]
          set a := x₀ % p; set b₁ := (u₁ * δ) % p; set b₂ := (u₂ * δ) % p
          have : a < p ∧ b₁ < p ∧ b₂ < p :=
            ⟨Nat.mod_lt _ hpos, Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩
          change (a + b₁) % p = (a + b₂) % p at h1'
          clear_value a b₁ b₂; clear * - h1' this
          by_cases c1 : a + b₁ < p <;> by_cases c2 : a + b₂ < p
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1'; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1'; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt c2] at h1'; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1'; omega
        exact prime_mul_mod_inj hp (by rw [Nat.mod_eq_of_lt hδp]; omega) hu1 hu2 hmul_eq
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card (fun r hr => ?_)).trans (by rw [Finset.card_range])
      rcases Finset.mem_image.1 hr with ⟨u, hu, rfl⟩
      exact Finset.mem_range.2 (Finset.mem_filter.1 hu).2
    · have hp : 0 < p := hpos
      set K := (w - 1) / δ + 1 with hK_ap
      set S := δ * (L - 1) + (w - 1) with hs_56
      let y₀ := (w - 1 + p - x₀ % p) % p
      have hy₀ : y₀ < p := Nat.mod_lt _ hp
      let target := (Finset.range (S / p + 1) ×ˢ Finset.range K).filter
        (fun kj => kj.1 < S / p ∨ kj.2 < (S % p) / δ + 1)
      have hmap : ∀ u ∈ F, ∃ k ≤ S / p,
          k * p + y₀ ≤ u * δ + (w - 1) ∧ u * δ ≤ k * p + y₀ ∧
            (k = S / p → u * δ + (w - 1) - (k * p + y₀) ≤ S % p) := by
        intro u hu
        rcases Finset.mem_filter.1 hu with ⟨huL, hur⟩
        have huL' : u ≤ L - 1 := by rw [Finset.mem_range] at huL; omega
        set r := (x₀ + u * δ) % p
        have hrw : r ≤ w - 1 := by omega
        set z := u * δ + (w - 1) - r
        have hzy : z % p = y₀ := by
          have hd := Nat.div_add_mod (x₀ + u * δ) p
          have hxm := Nat.div_add_mod x₀ p
          have hzr : z + r = u * δ + (w - 1) :=
            Nat.sub_add_cancel (le_trans hrw (Nat.le_add_left _ _))
          have hsum : x₀ % p + z + p * (x₀ / p) = w - 1 + p * ((x₀ + u * δ) / p) := by
            change p * ((x₀ + u * δ) / p) + r = x₀ + u * δ at hd
            generalize (x₀ + u * δ) / p = q1 at hd ⊢
            generalize x₀ / p = q2 at hxm ⊢; generalize x₀ % p = r2 at hxm ⊢
            clear_value r z; clear * - hd hxm hzr; omega
          have hm0 : (x₀ % p + z % p) % p = (w - 1) % p := by
            have hc := congrArg (fun n => n % p) hsum
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hc
            rw [Nat.add_mod_mod]; exact hc
          have h1 : x₀ % p < p := Nat.mod_lt _ hpos
          have h2 : z % p < p := Nat.mod_lt _ hpos
          have hw' : (w - 1) % p < p := Nat.mod_lt _ hpos
          have hy' : y₀ = ((w - 1) % p + p - x₀ % p) % p := by
            dsimp only [y₀]
            rw [show w - 1 + p - x₀ % p = (w - 1) + (p - x₀ % p) by omega,
              show (w - 1) % p + p - x₀ % p = (w - 1) % p + (p - x₀ % p) by omega,
              Nat.mod_add_mod]
          rw [hy']
          clear hd hxm hsum hy'
          generalize (w - 1) % p = wm at hm0 hw' ⊢
          generalize x₀ % p = xm at hm0 h1 ⊢
          generalize z % p = zm at hm0 h2 ⊢
          clear * - hm0 h1 h2 hw'
          by_cases hle : xm ≤ wm
          · rw [show wm + p - xm = (wm - xm) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
            by_cases hs : xm + zm < p
            · rw [Nat.mod_eq_of_lt hs] at hm0; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm0; omega
          · rw [Nat.mod_eq_of_lt (show wm + p - xm < p by omega)]
            by_cases hs : xm + zm < p
            · rw [Nat.mod_eq_of_lt hs] at hm0; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm0; omega
        set k := z / p
        have hzk : z = k * p + y₀ := by
          have hd := Nat.div_add_mod z p; rw [Nat.mul_comm p k, hzy] at hd; exact hd.symm
        have hudS : u * δ + (w - 1) ≤ S := by
          have hm := Nat.mul_le_mul_left δ huL'
          rw [Nat.mul_comm δ u] at hm
          exact Nat.add_le_add_right hm _
        have hzS : z ≤ S := (Nat.sub_le _ _).trans hudS
        have hzr : z + r = u * δ + (w - 1) :=
          Nat.sub_add_cancel (le_trans hrw (Nat.le_add_left _ _))
        refine ⟨k, Nat.div_le_div_right hzS,
          by rw [← hzk]; exact Nat.sub_le _ _,
          by clear_value r z k; clear * - hzk hzr hrw; omega, fun hkeq => ?_⟩
        have hdS := Nat.div_add_mod S p
        rw [← hkeq, Nat.mul_comm p k] at hdS
        generalize S % p = sp at hdS ⊢
        generalize u * δ = ud at hudS hzr ⊢; generalize k * p = kp at hdS hzk ⊢
        clear_value r z k S; clear * - hudS hdS hzk hzr; omega
      let f : ℕ → ℕ × ℕ := fun u =>
        if hu : u ∈ F then
          let k := Classical.choose (hmap u hu)
          (k, (u * δ + (w - 1) - (k * p + y₀)) / δ)
        else (0, 0)
      have hf_mem : ∀ u ∈ F, f u ∈ target := by
        intro u hu
        simp only [f, hu, ↓reduceDIte, target, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]
        set k := Classical.choose (hmap u hu) with hs_60
        rcases Classical.choose_spec (hmap u hu) with ⟨hkS, h1, h2, h3⟩
        have hdiff : u * δ + (w - 1) - (k * p + y₀) ≤ w - 1 :=
          Nat.sub_le_of_le_add (by rw [Nat.add_comm (w - 1)]; exact Nat.add_le_add_right h2 _)
        have hjK : (u * δ + (w - 1) - (k * p + y₀)) / δ < K :=
          hK_ap ▸ Nat.lt_succ_of_le (Nat.div_le_div_right hdiff)
        refine ⟨⟨Nat.lt_succ_of_le hkS, hjK⟩, ?_⟩
        by_cases hkeq : k = S / p
        · right; exact Nat.lt_succ_of_le (Nat.div_le_div_right (h3 hkeq))
        · exact Or.inl (lt_of_le_of_ne hkS hkeq)
      have hf_inj : Set.InjOn f (F : Set ℕ) := by
        intro u₁ h1 u₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        simp only [f, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
        set k₁ := Classical.choose (hmap u₁ h1) with hs_61
        set k₂ := Classical.choose (hmap u₂ h2) with hs_62
        rcases Classical.choose_spec (hmap u₁ h1) with ⟨_, ha1, hb1, _⟩
        rcases Classical.choose_spec (hmap u₂ h2) with ⟨_, ha2, hb2, _⟩
        rcases heq with ⟨hk, hj⟩
        change k₁ = k₂ at hk
        change k₁ * p + y₀ ≤ u₁ * δ + (w - 1) at ha1
        change u₁ * δ ≤ k₁ * p + y₀ at hb1
        change k₂ * p + y₀ ≤ u₂ * δ + (w - 1) at ha2
        change u₂ * δ ≤ k₂ * p + y₀ at hb2
        change (u₁ * δ + (w - 1) - (k₁ * p + y₀)) / δ =
          (u₂ * δ + (w - 1) - (k₂ * p + y₀)) / δ at hj
        rw [← hk] at ha2 hb2 hj
        clear_value k₁; clear * - hδ ha1 hb1 ha2 hb2 hj
        by_contra hne
        by_cases hlt : u₁ < u₂
        · have : u₁ * δ + δ ≤ u₂ * δ := by
            have := Nat.mul_le_mul_right δ (show u₁ + 1 ≤ u₂ by omega)
            rwa [Nat.add_mul, one_mul] at this
          have hadd : u₂ * δ + (w - 1) - (k₁ * p + y₀) =
              (u₁ * δ + (w - 1) - (k₁ * p + y₀)) + (u₂ - u₁) * δ := by
            rw [Nat.sub_mul]; omega
          have hpos : 1 ≤ u₂ - u₁ := by omega
          rw [hadd, Nat.add_mul_div_right _ _ (by omega)] at hj
          omega
        · have : u₂ * δ + δ ≤ u₁ * δ := by
            have := Nat.mul_le_mul_right δ (show u₂ + 1 ≤ u₁ by omega)
            rwa [Nat.add_mul, one_mul] at this
          have hadd : u₁ * δ + (w - 1) - (k₁ * p + y₀) =
              (u₂ * δ + (w - 1) - (k₁ * p + y₀)) + (u₁ - u₂) * δ := by
            rw [Nat.sub_mul]; omega
          have hpos : 1 ≤ u₁ - u₂ := by omega
          rw [hadd, Nat.add_mul_div_right _ _ (by omega)] at hj
          omega
      have ht_card : target.card = (S / p) * K + min K ((S % p) / δ + 1) := by
        let T₁ := Finset.range (S / p) ×ˢ Finset.range K
        let T₂ := ({S / p} : Finset ℕ) ×ˢ Finset.range (min K ((S % p) / δ + 1))
        have heq : target = T₁ ∪ T₂ := by
          ext ⟨k, j⟩
          simp only [target, T₁, T₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_union, Finset.mem_singleton, lt_min_iff]
          generalize S / p = qS; generalize (S % p) / δ + 1 = rS; clear_value K; clear * -; omega
        have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.2 (fun ⟨k, j⟩ h1 h2 => by
          simp only [T₁, T₂, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2
          omega)
        rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
          Finset.card_range, Finset.card_range, Finset.card_singleton, Finset.card_range, one_mul]
      rw [← ht_card, ← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_le_card (fun y hy => by
        rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩; exact hf_mem u hu)

/-- Lower bound on the number of hits of a step-`δ` AP of length `L` in `[0, g - 1]` mod `p`:
each multiple of `p` in `(x₀, x₀ + δ * (L - 1) + g - (p - 1)]` forces points in `[0, g - 1]`. -/
private def apLb (p δ L g : ℕ) : ℕ :=
  if L = 0 ∨ δ = 0 ∨ g < δ ∨ p < g then 0
  else if δ * (L - 1) + g + 1 ≤ p then 0
  else min g (δ * (L - 1) + g + 1 - p) / δ

private lemma ap_arc_card_ge {p δ L g : ℕ} (hp : 0 < p) (x₀ : ℕ) :
    apLb p δ L g ≤ ((Finset.range L).filter (fun u => (x₀ + u * δ) % p < g)).card := by
  simp only [apLb]
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · have hL1 : 1 ≤ L := by omega
    have hδ1 : 1 ≤ δ := by omega
    have hgd : δ ≤ g := by omega
    let F := (Finset.range L).filter (fun u => (x₀ + u * δ) % p < g)
    change min g (δ * (L - 1) + g + 1 - p) / δ ≤ F.card
    by_cases hgp : p ≤ g
    · have hg_eq : g = p := by omega
      have hfilt : F = Finset.range L :=
        Finset.filter_true_of_mem (fun u _ => (Nat.mod_lt _ hp).trans_le hgp)
      rw [hfilt, Finset.card_range]
      have hle : min g (δ * (L - 1) + g + 1 - p) ≤ δ * L :=
        (Nat.min_le_right _ _).trans (by
          have hmul : δ * L = δ * (L - 1) + δ := by
            conv_lhs => rw [show L = (L - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega)
      exact (Nat.div_le_div_right hle).trans (by rw [Nat.mul_div_cancel_left _ hδ1])
    set W := min g (δ * (L - 1) + g + 1 - p)
    have hW1 : W ≤ g := Nat.min_le_left _ _
    have hW2 : W + p ≤ δ * (L - 1) + g + 1 := by
      have hm := Nat.min_le_right g (δ * (L - 1) + g + 1 - p)
      change W ≤ _ at hm; clear_value W; clear * - hm h2; omega
    clear_value W
    set s₀ := x₀ % p
    have hsp : s₀ < p := Nat.mod_lt x₀ hp
    have hmemF : ∀ u : ℕ, u * δ ≤ δ * (L - 1) →
        (s₀ + u * δ < g ∨ (p ≤ s₀ + u * δ ∧ s₀ + u * δ < p + g)) → u ∈ F := by
      intro u hu hmod
      have huL : u < L := by
        by_contra hge
        have hm := Nat.mul_le_mul_right δ (show (L - 1) + 1 ≤ u by clear * - hge hL1; omega)
        rw [Nat.add_mul, one_mul, Nat.mul_comm (L - 1) δ] at hm
        clear * - hm hu hδ1; omega
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 huL, ?_⟩
      rw [← Nat.mod_add_mod]
      change (s₀ + u * δ) % p < g
      clear_value s₀
      rcases hmod with hlo | ⟨h1', h2'⟩
      · rw [Nat.mod_eq_of_lt (lt_trans hlo (Nat.lt_of_not_ge hgp))]; exact hlo
      · rw [Nat.mod_eq_sub_mod h1', Nat.mod_eq_of_lt (by clear * - h1' h2' hgp; omega)]
        clear * - h1' h2'; omega
    clear_value s₀
    let u₁ := (p - s₀ + δ - 1) / δ
    have hu₁_b : p ≤ s₀ + u₁ * δ ∧ s₀ + u₁ * δ < p + δ := by
      have hd := Nat.div_add_mod (p - s₀ + δ - 1) δ
      have hr := Nat.mod_lt (p - s₀ + δ - 1) hδ1
      rw [Nat.mul_comm δ u₁] at hd
      generalize (p - s₀ + δ - 1) % δ = rm at hd hr
      clear_value u₁; clear * - hd hr hsp hδ1; omega
    clear_value u₁
    have hmul_lt : ∀ k m : ℕ, k < m / δ → k * δ + δ ≤ m := fun k m hk => by
      have hm := (Nat.mul_le_mul_right δ (Nat.succ_le_of_lt hk)).trans (Nat.div_mul_le_self m δ)
      rwa [Nat.succ_mul] at hm
    by_cases hc1 : s₀ + W ≤ g
    · have hsub : Finset.range (W / δ) ⊆ F := fun u hu => by
        have hum := hmul_lt u W (Finset.mem_range.1 hu)
        exact hmemF u (by clear * - hum hW2 hδ1 hgp; omega)
          (Or.inl (by clear * - hum hc1 hδ1; omega))
      exact (Finset.card_range (W / δ)) ▸ Finset.card_le_card hsub
    · by_cases hc2 : g ≤ s₀
      · have hsub : (Finset.range (W / δ)).image (fun i => u₁ + i) ⊆ F := fun u hu => by
          rcases Finset.mem_image.1 hu with ⟨i, hi, rfl⟩
          have him := hmul_lt i W (Finset.mem_range.1 hi)
          have hadd : (u₁ + i) * δ = u₁ * δ + i * δ := Nat.add_mul u₁ i δ
          exact hmemF (u₁ + i) (by clear * - him hadd hu₁_b hc2 hW2; omega)
            (Or.inr (by clear * - him hadd hu₁_b hW1; omega))
        have hci : ((Finset.range (W / δ)).image (fun i => u₁ + i)).card = W / δ := by
          rw [Finset.card_image_of_injective _ (add_right_injective u₁), Finset.card_range]
        exact hci ▸ Finset.card_le_card hsub
      · set a := g - s₀
        have ha_eq : a + s₀ = g ∧ a < W := by clear * - hc1 hc2; omega
        clear_value a
        let k₁ := (a + δ - 1) / δ
        let k₂ := (W - a) / δ
        let S₁ := Finset.range k₁
        let S₂ := (Finset.range k₂).image (fun i => u₁ + i)
        have hS1 : S₁ ⊆ F := fun u hu => by
          have hum := hmul_lt u (a + δ - 1) (Finset.mem_range.1 hu)
          clear_value k₁ k₂
          exact hmemF u (by clear * - hum ha_eq hW2 hgp hδ1; omega)
            (Or.inl (by clear * - hum ha_eq hδ1; omega))
        have hS2 : S₂ ⊆ F := fun u hu => by
          rcases Finset.mem_image.1 hu with ⟨i, hi, rfl⟩
          have him := hmul_lt i (W - a) (Finset.mem_range.1 hi)
          have hadd : (u₁ + i) * δ = u₁ * δ + i * δ := Nat.add_mul u₁ i δ
          clear_value k₁ k₂
          exact hmemF (u₁ + i) (by clear * - him hadd hu₁_b ha_eq hW2; omega)
            (Or.inr (by clear * - him hadd hu₁_b ha_eq hW1; omega))
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 (fun u a1 a2 => by
          have hum := hmul_lt u (a + δ - 1) (Finset.mem_range.1 a1)
          rcases Finset.mem_image.1 a2 with ⟨i, _, rfl⟩
          have hle : u₁ * δ ≤ (u₁ + i) * δ := Nat.mul_le_mul_right δ (Nat.le_add_right _ _)
          clear_value k₁ k₂; clear * - hum hle hu₁_b ha_eq hgp; omega)
        have hsum_ge : W / δ ≤ k₁ + k₂ := by
          have d1 := Nat.div_add_mod (a + δ - 1) δ
          have r1 := Nat.mod_lt (a + δ - 1) hδ1
          have d2 := Nat.div_add_mod (W - a) δ
          have r2 := Nat.mod_lt (W - a) hδ1
          have dW := Nat.div_mul_le_self W δ
          rw [Nat.mul_comm δ k₁] at d1; rw [Nat.mul_comm δ k₂] at d2
          generalize (a + δ - 1) % δ = m1 at d1 r1
          generalize (W - a) % δ = m2 at d2 r2
          by_contra hlt
          have hm := Nat.mul_le_mul_right δ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
          rw [Nat.succ_mul, Nat.add_mul] at hm
          clear_value k₁ k₂; clear * - d1 r1 d2 r2 dW hm ha_eq; omega
        refine hsum_ge.trans ?_
        have hsc : (S₁ ∪ S₂).card = k₁ + k₂ := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_range,
            Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range]
        rw [← hsc]
        exact Finset.card_le_card (Finset.union_subset hS1 hS2)

/-- Cyclic-arc and sign-reversal corollary: for any `a < p`, any `w, g`, and any step `d` with
`d % p = δ` or `d % p = p - δ` (`1 ≤ δ < p`, `L ≤ p`), the number of `u < L` with
`((x₀ + u * d) % p + p - a) % p < w` is at most `apUb p δ L w` and at least `apLb p δ L w`. -/
private lemma ap_cyclic_arc_bounds {p d δ L a w : ℕ} (hp : p.Prime) (hδ1 : 1 ≤ δ) (hδp : δ < p)
    (hLp : L ≤ p) (hd : d % p = δ ∨ d % p = p - δ) (x₀ : ℕ) :
    let F := (Finset.range L).filter (fun u => ((x₀ + u * d) % p + p - a % p) % p < w)
    apLb p δ L w ≤ F.card ∧ F.card ≤ apUb p δ L w := by
  intro F
  have hpos : 0 < p := hp.pos
  have hshift : ∀ z : ℕ, (z % p + p - a % p) % p = (z + (p - a % p)) % p := by
    intro z
    have := Nat.mod_lt a hpos
    rw [← Nat.mod_add_mod, show z % p + (p - a % p) = z % p + p - a % p by omega]
  rcases hd with hd1 | hd2
  · let y₀ := x₀ + (p - a % p)
    have heq : F = (Finset.range L).filter (fun u => (y₀ + u * δ) % p < w) := by
      ext u; simp only [F, y₀, Finset.mem_filter]
      refine and_congr_right (fun _ => ?_)
      rw [hshift, show x₀ + u * d + (p - a % p) = x₀ + (p - a % p) + u * d by omega,
        Nat.add_mod _ (u * d), Nat.mul_mod u d, hd1, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [heq]
    exact ⟨ap_arc_card_ge hpos y₀, ap_arc_card_le hp hδ1 hδp hLp y₀⟩
  · by_cases hL0 : L = 0
    · subst hL0; simp [F, apLb, apUb]
    · let y₀ := x₀ + (L - 1) * d + (p - a % p)
      have hcard : F.card = ((Finset.range L).filter (fun v => (y₀ + v * δ) % p < w)).card := by
        have himg : F = ((Finset.range L).filter (fun v => (y₀ + v * δ) % p < w)).image
            (fun v => L - 1 - v) := by
          ext u; simp only [F, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          have hstep : ∀ v < L, (y₀ + v * δ) % p =
              (x₀ + (L - 1 - v) * d + (p - a % p)) % p := by
            intro v hv
            have hsum : (d % p + δ) % p = 0 := by
              rw [hd2, show p - δ + δ = p by omega, Nat.mod_self]
            have hvsum : (v * d + v * δ) % p = 0 := by
              rw [← Nat.mul_add, Nat.mul_mod, ← Nat.mod_add_mod, hsum, mul_zero, Nat.zero_mod]
            rw [show y₀ + v * δ = x₀ + (L - 1 - v) * d + (p - a % p) + (v * d + v * δ) by
              simp only [y₀]
              have : (L - 1) * d = (L - 1 - v) * d + v * d := by
                rw [← Nat.add_mul, show L - 1 - v + v = L - 1 by omega]
              omega, Nat.add_mod, hvsum, add_zero, Nat.mod_mod]
          constructor
          · rintro ⟨hu, hur⟩
            refine ⟨L - 1 - u, ⟨by omega, ?_⟩, by omega⟩
            rw [hstep (L - 1 - u) (by omega), show L - 1 - (L - 1 - u) = u by omega, ← hshift]
            exact hur
          · rintro ⟨v, ⟨hv, hvr⟩, rfl⟩
            refine ⟨by omega, ?_⟩
            rw [hshift, ← hstep v hv]; exact hvr
        rw [himg, Finset.card_image_of_injOn (fun v₁ h1 v₂ h2 h => by
          have := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
          have := Finset.mem_range.1 (Finset.mem_filter.1 h2).1
          omega)]
      rw [hcard]
      exact ⟨ap_arc_card_ge hpos y₀, ap_arc_card_le hp hδ1 hδp hLp y₀⟩

/-- Monotonicity of `apUb` and `apLb` in the progression length `L`, plus linear upper bound
`p * apUb p d L w ≤ K * (d * (L - 1) + w - 1 + p)` (for `L ≥ 1, w ≥ 1, d ≥ 1`). -/
private lemma apUb_linear_le {p d L w : ℕ} (_hp : 0 < p) (_hd : 1 ≤ d) (hL : 1 ≤ L) (hw : 1 ≤ w) :
    p * apUb p d L w ≤ ((w - 1) / d + 1) * (d * (L - 1) + (w - 1) + p) := by
  have hne : ¬ (L = 0 ∨ w = 0) := by omega
  simp only [apUb, hne, ↓reduceIte]
  set K := (w - 1) / d + 1 with hs_67
  set S := d * (L - 1) + (w - 1) with hs_68
  have h1 : apUb p d L w ≤ (S / p + 1) * K := by
    simp only [apUb, hne, ↓reduceIte]
    have h2 : min L (min w (S / p * K + min K (S % p / d + 1))) ≤ S / p * K + K :=
      (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans
        (Nat.add_le_add_left (Nat.min_le_left _ _) _))
    rwa [Nat.add_mul, one_mul]
  calc p * min L (min w (S / p * K + min K (S % p / d + 1)))
      ≤ p * ((S / p + 1) * K) := by
        refine Nat.mul_le_mul_left p ?_
        rw [Nat.add_mul, one_mul]
        exact (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans
          (Nat.add_le_add_left (Nat.min_le_left _ _) _))
    _ = K * (p * (S / p) + p) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ K, Nat.mul_add, Nat.mul_one]
    _ ≤ K * (S + p) := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.mul_div_le S p) p)

private lemma apUb_mono_L {p δ L₁ L₂ w : ℕ} (_hp : 0 < p) (_hδ : 1 ≤ δ) (hL : L₁ ≤ L₂) :
    apUb p δ L₁ w ≤ apUb p δ L₂ w := by
  by_cases h1 : L₁ = 0 ∨ w = 0
  · simp only [apUb, h1, ↓reduceIte]; exact Nat.zero_le _
  · have h2 : ¬ (L₂ = 0 ∨ w = 0) := by omega
    simp only [apUb, h1, h2, ↓reduceIte]
    refine min_le_min hL (min_le_min le_rfl ?_)
    set K := (w - 1) / δ + 1 with hs_69
    set S₁ := δ * (L₁ - 1) + (w - 1) with hs_70
    set S₂ := δ * (L₂ - 1) + (w - 1) with hs_71
    have hS : S₁ ≤ S₂ := Nat.add_le_add_right (Nat.mul_le_mul_left δ (by omega)) _
    by_cases hq : S₁ / p = S₂ / p
    · rw [hq]
      have hr : S₁ % p ≤ S₂ % p := by
        have h1 := Nat.div_add_mod S₁ p; have h2 := Nat.div_add_mod S₂ p; rw [hq] at h1; omega
      exact Nat.add_le_add_left (min_le_min le_rfl
        (Nat.add_le_add_right (Nat.div_le_div_right hr) 1)) _
    · have hqlt : S₁ / p + 1 ≤ S₂ / p := by
        have := Nat.div_le_div_right (c := p) hS; omega
      calc S₁ / p * K + min K (S₁ % p / δ + 1)
          ≤ (S₁ / p + 1) * K := by
              rw [Nat.add_mul, one_mul]; have := Nat.min_le_left K (S₁ % p / δ + 1); omega
        _ ≤ S₂ / p * K := Nat.mul_le_mul_right K hqlt
        _ ≤ S₂ / p * K + min K (S₂ % p / δ + 1) := Nat.le_add_right _ _

private lemma apLb_mono_L {p δ L₁ L₂ g : ℕ} (hL : L₁ ≤ L₂) :
    apLb p δ L₁ g ≤ apLb p δ L₂ g := by
  by_cases h1 : L₁ = 0 ∨ δ = 0 ∨ g < δ ∨ p < g
  · rw [apLb, if_pos h1]; exact Nat.zero_le _
  · have h2 : ¬ (L₂ = 0 ∨ δ = 0 ∨ g < δ ∨ p < g) := by omega
    rw [apLb, if_neg h1, apLb, if_neg h2]
    have hmul : δ * (L₁ - 1) ≤ δ * (L₂ - 1) := Nat.mul_le_mul_left δ (by omega)
    by_cases c1 : δ * (L₁ - 1) + g + 1 ≤ p
    · rw [if_pos c1]; · exact Nat.zero_le _
    · rw [if_neg c1, if_neg (by omega)]
      exact Nat.div_le_div_right (min_le_min le_rfl (by omega))

/-- Certificate C1 (`k = 1`, direct and split forms): turns either numerical inequality into
`generic_upper_of_ap_sum_lt`. -/
private lemma generic_upper_of_cert_c1 {p q s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpq : p < q) (hq2p : q < 2 * p) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 < s) (hs_hi : 3 * s ≤ q - 2)
    (hcert :
      let h := (p + 1) / 2
      let d := q - p
      let t := d / 2
      let K₂ := (s - t - 1) / d + 1
      let KC := (s - 1) / d + 1
      ((1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s) ∨
      (d < s - t ∧
        max 2 KC * d * (h - 2) + (t - 1 + p) + (d - 1 + p) + p * (s - t - d) +
          KC * (s - 1 + p) < p * s)) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hodd_p : p % 2 = 1 := prime_odd_of_ge hp (le_trans (leRfl rfl) hp5)
  have hs3 : 3 ≤ s := by
    by_contra hlt; have hs1 : s = 1 := by omega
    have h0a : (q - p) / 2 = 0 := by omega
    dsimp only at hcert; rw [hs1, h0a, Nat.sub_self, Nat.zero_div] at hcert; omega
  refine generic_upper_of_ap_sum_lt hp hp5 hpq (by omega) hodd_q hodd_s hs3 (by omega) hs_hi ?_
  intro x₀ hx₀ y₀ hy₀ LA LC hLA1 hLC1 hLsum
  let h := (p + 1) / 2
  let d := q - p
  let t := d / 2
  have hcert_h : holdProp _ := hcert; clear hcert
  have hd_b : 1 ≤ d ∧ d < p ∧ 1 ≤ t ∧ (t - 1) / d + 1 = 1 ∧ LA ≤ p ∧ LC ≤ p ∧
      t < s ∧ (p - s) / 2 + s = (p + s) / 2 ∧ (p + s) / 2 ≤ p ∧ LA - 1 + (LC - 1) = h - 2 := by
    refine ⟨by clear * - hpq; omega, by clear * - hpq hq2p; omega,
      by clear * - hpq hodd_p hodd_q; omega,
      by rw [Nat.div_eq_of_lt (by clear * - hpq hodd_p hodd_q; omega)], ?_⟩
    clear * - hp5 hpq hq2p hodd_p hodd_s hs3 hs_lo hs_hi hLA1 hLC1 hLsum; omega
  have hdm : d % p = d := Nat.mod_eq_of_lt hd_b.2.1
  have hsub_arc : ∀ a₀ w : ℕ, a₀ + w ≤ p →
      ((Finset.range LA).filter (fun u =>
        a₀ ≤ (x₀ + u * d) % p ∧ (x₀ + u * d) % p < a₀ + w)).card ≤ apUb p d LA w :=
    fun a₀ w haw => (Finset.card_le_card (fun u hu => by
      rcases Finset.mem_filter.1 hu with ⟨huL, h1, h2⟩
      exact Finset.mem_filter.2 ⟨huL, (mod_arc_iff_sub hp.pos haw (Nat.mod_lt _ hp.pos)).1
        ⟨h1, h2⟩⟩)).trans
      (ap_cyclic_arc_bounds (a := a₀) (w := w) (δ := d) hp hd_b.1 hd_b.2.1 hd_b.2.2.2.2.1
        (Or.inl hdm) x₀).2
  have hC_ub : ((Finset.range LC).filter (fun v =>
      (p - (q - s) / 2 % p + p - (y₀ + v * d) % p) % p < s)).card ≤ apUb p d LC s := by
    let a := (q - s) / 2 % p
    have heq : (Finset.range LC).filter (fun v => (p - a + p - (y₀ + v * d) % p) % p < s) =
        (Finset.range LC).filter (fun v =>
          ((p - a + p - y₀ % p + v * (p - d)) % p + p - 0 % p) % p < s) := by
      ext v; simp only [Finset.mem_filter]
      refine and_congr_right (fun _ => ?_)
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod,
        neg_shift_ap_mod_eq hp.pos (Nat.mod_lt _ hp.pos) (Nat.le_of_lt hd_b.2.1)]
    rw [heq]
    exact (ap_cyclic_arc_bounds (a := 0) (δ := d) hp hd_b.1 hd_b.2.1 hd_b.2.2.2.2.2.1
      (Or.inr (Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hd_b.1))) (p - a + p - y₀ % p)).2
  have hAt_ub : ((Finset.range LA).filter (fun u => (x₀ + u * d) % p < t)).card ≤
      apUb p d LA t := ap_arc_card_le hp hd_b.1 hd_b.2.1 hd_b.2.2.2.2.1 x₀
  dsimp only
  set FA := (Finset.range LA).filter (fun u =>
    let r := (x₀ + u * d) % p
    r < t ∨ ((p - s) / 2 + t ≤ r ∧ r < (p + s) / 2))
  set FC := (Finset.range LC).filter (fun v =>
    (p - (q - s) / 2 % p + p - (y₀ + v * d) % p) % p < s)
  have hCt := apUb_linear_le (p := p) (d := d) (L := LC) (w := s) hp.pos hd_b.1 hLC1
    (le_trans (leRfl rfl) hs3)
  have hAtt := apUb_linear_le (p := p) (d := d) (L := LA) (w := t) hp.pos hd_b.1 hLA1 hd_b.2.2.1
  rw [hd_b.2.2.2.1, one_mul] at hAtt
  set K₂ := (s - t - 1) / d + 1 with hs_79
  set KC := (s - 1) / d + 1 with hs_80
  have hKC_le : KC ≤ 1 + K₂ := by
    have hts : t < s ∧ t ≤ d := ⟨hd_b.2.2.2.2.2.2.1, Nat.div_le_self d 2⟩
    have hdiv := Nat.div_le_div_right (c := d)
      (show s - 1 ≤ s - t - 1 + d by generalize t = t₀ at hts ⊢; clear * - hts; omega)
    rw [Nat.add_div_right _ hd_b.1] at hdiv
    rw [Nat.add_comm 1 K₂]; exact Nat.add_le_add_right hdiv 1
  rcases hcert_h with hc1a | ⟨hdst, hc1b⟩
  · have hps_eq : (p - s) / 2 + t + (s - t) = (p + s) / 2 := by
      have e1 := hd_b.2.2.2.2.2.2.1; have e2 := hd_b.2.2.2.2.2.2.2.1
      generalize (p - s) / 2 = ps1 at e2 ⊢; generalize (p + s) / 2 = ps2 at e2 ⊢
      generalize t = t₀ at e1 ⊢; clear * - e1 e2; omega
    have hFA : FA.card ≤ apUb p d LA t + apUb p d LA (s - t) :=
      (Finset.card_le_card (fun u hu => by
        rcases Finset.mem_filter.1 hu with ⟨huL, h1 | h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huL, h1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨huL, h2.1, by rw [hps_eq]; exact h2.2⟩))).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hAt_ub
          (hsub_arc ((p - s) / 2 + t) (s - t) (hps_eq.symm ▸ hd_b.2.2.2.2.2.2.2.2.1))))
    have hA2t := apUb_linear_le hp.pos hd_b.1 hLA1
      (Nat.sub_pos_of_lt hd_b.2.2.2.2.2.2.1)
    have hmul_sum : p * (FA.card + FC.card) ≤
        (1 + K₂) * (d * (LA - 1)) + KC * (d * (LC - 1)) +
          (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) := by
      have hpFA : p * (FA.card + FC.card) ≤
          p * apUb p d LA t + p * apUb p d LA (s - t) + p * apUb p d LC s := by
        simpa only [Nat.mul_add] using Nat.mul_le_mul_left p (Nat.add_le_add hFA hC_ub)
      have hexp1 : K₂ * (d * (LA - 1) + (s - t - 1) + p) =
          K₂ * (d * (LA - 1)) + K₂ * (s - t - 1 + p) := by
        rw [Nat.add_assoc, Nat.mul_add]
      have hexp2 : KC * (d * (LC - 1) + (s - 1) + p) =
          KC * (d * (LC - 1)) + KC * (s - 1 + p) := by
        rw [Nat.add_assoc, Nat.mul_add]
      have hexp3 : (1 + K₂) * (d * (LA - 1)) = d * (LA - 1) + K₂ * (d * (LA - 1)) := by
        rw [Nat.add_mul, one_mul]
      rw [← hs_79, hexp1] at hA2t; rw [hexp2] at hCt
      rw [Nat.add_assoc (d * (LA - 1))] at hAtt
      have s123 := Nat.add_le_add (Nat.add_le_add hAtt hA2t) hCt
      exact hpFA.trans (by clear * - s123 hexp3; omega)
    have hcomb : (1 + K₂) * (d * (LA - 1)) + KC * (d * (LC - 1)) ≤
        (1 + K₂) * d * (h - 2) := by
      calc (1 + K₂) * (d * (LA - 1)) + KC * (d * (LC - 1))
          ≤ (1 + K₂) * (d * (LA - 1)) + (1 + K₂) * (d * (LC - 1)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hKC_le) _
        _ = (1 + K₂) * d * (LA - 1 + (LC - 1)) := by
            rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]
        _ = (1 + K₂) * d * (h - 2) := by rw [hd_b.2.2.2.2.2.2.2.2.2]
    have hlt_p : p * (FA.card + FC.card) < p * s :=
      Nat.lt_of_le_of_lt (hmul_sum.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hcomb _) _) _)) hc1a
    exact (Nat.mul_lt_mul_left hp.pos).1 hlt_p
  · have hFA : FA.card ≤ apUb p d LA t + apUb p d LA d + (s - t - d) := by
      let a₁ := (p - s) / 2 + t
      let a₂ := a₁ + d
      have hdst' : d < s - t := hdst
      have ha_eq : a₂ + (s - t - d) = (p + s) / 2 := by
        have e := hd_b.2.2.2.2.2.2.2.1; dsimp only [a₂, a₁]
        clear * - hdst' e; omega
      have ha_le : a₂ + (s - t - d) ≤ p := ha_eq.symm ▸ hd_b.2.2.2.2.2.2.2.2.1
      have h1' := hsub_arc a₁ d (le_trans (Nat.le_add_right _ _) ha_le)
      have h2' : ((Finset.range LA).filter (fun u =>
          a₂ ≤ (x₀ + u * d) % p ∧ (x₀ + u * d) % p < a₂ + (s - t - d))).card ≤ s - t - d := by
        refine (hsub_arc a₂ (s - t - d) ha_le).trans ?_
        have hne : ¬ (LA = 0 ∨ s - t - d = 0) :=
          fun h => h.elim (by clear * - hLA1; omega)
            (Nat.ne_of_gt (Nat.sub_pos_of_lt hdst'))
        simp only [apUb, hne, ↓reduceIte]
        exact (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
      refine (Finset.card_le_card (fun u hu => ?_)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hAt_ub h1')) h2'))
      rcases Finset.mem_filter.1 hu with ⟨huL, hc | ⟨hc1, hc2⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huL, hc⟩))
      · by_cases hmid : (x₀ + u * d) % p < a₁ + d
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨huL, hc1, hmid⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨huL, Nat.le_of_not_lt hmid, by rwa [ha_eq]⟩)
    have hAd := apUb_linear_le hp.pos hd_b.1 hLA1 (w := d) hd_b.1
    rw [show (d - 1) / d + 1 = 1 by
      rw [Nat.div_eq_of_lt (Nat.sub_lt hd_b.1 Nat.one_pos)], one_mul] at hAd
    have hcomb : 2 * (d * (LA - 1)) + KC * (d * (LC - 1)) ≤ max 2 KC * d * (h - 2) := by
      calc 2 * (d * (LA - 1)) + KC * (d * (LC - 1))
          ≤ max 2 KC * (d * (LA - 1)) + max 2 KC * (d * (LC - 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
              (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
        _ = max 2 KC * d * (LA - 1 + (LC - 1)) := by
            rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]
        _ = max 2 KC * d * (h - 2) := by rw [hd_b.2.2.2.2.2.2.2.2.2]
    have hlt_p : p * (FA.card + FC.card) < p * s := by
      have hp1 := Nat.mul_le_mul_left p (Nat.add_le_add hFA hC_ub)
      simp only [Nat.mul_add] at hp1
      rw [Nat.add_assoc, Nat.mul_add] at hCt
      rw [Nat.add_assoc (d * (LA - 1))] at hAtt hAd
      have hsum3 := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hAtt hAd) (le_refl (p * (s - t - d)))) hCt
      have hrearr : d * (LA - 1) + (t - 1 + p) + (d * (LA - 1) + (d - 1 + p)) +
          p * (s - t - d) + (KC * (d * (LC - 1)) + KC * (s - 1 + p)) =
          (2 * (d * (LA - 1)) + KC * (d * (LC - 1))) + (t - 1 + p) + (d - 1 + p) +
          p * (s - t - d) + KC * (s - 1 + p) := by rw [Nat.two_mul]; ac_rfl
      refine Nat.lt_of_le_of_lt (Nat.le_trans (by rw [Nat.mul_add]) (hp1.trans (hsum3.trans ?_)))
        hc1b
      rw [hrearr]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right hcomb _) _) _) _
    exact (Nat.mul_lt_mul_left hp.pos).1 hlt_p

/-- Certificate C2 (`k = 2` parity split into even and odd indices, three-zone cut): given `d₂`
with `(2 * d) % p = d₂ ∨ (2 * d) % p = p - d₂` (`1 ≤ d₂ < p`) and cutoffs `Lc₁ < h`, `La₃ ≤ h`
certifying small `LA` via the complement of `-E_q`, large `LA` via the two complement arcs of
`E_p`, and intermediate `LA` via `apUb`, Hall's condition holds. -/
private lemma parity_split_ap_bounds {p d d₂ L a w : ℕ} (hp : p.Prime) (hd₂1 : 1 ≤ d₂)
    (hd₂p : d₂ < p) (hLp : L ≤ p) (hd₂ : (2 * d) % p = d₂ ∨ (2 * d) % p = p - d₂) (x₀ : ℕ) :
    let F := (Finset.range L).filter (fun u => ((x₀ + u * d) % p + p - a % p) % p < w)
    apLb p d₂ ((L + 1) / 2) w + apLb p d₂ (L / 2) w ≤ F.card ∧
      F.card ≤ apUb p d₂ ((L + 1) / 2) w + apUb p d₂ (L / 2) w := by
  intro F
  let F₀ := (Finset.range ((L + 1) / 2)).filter
    (fun k => ((x₀ + k * (2 * d)) % p + p - a % p) % p < w)
  let F₁ := (Finset.range (L / 2)).filter
    (fun k => ((x₀ + d + k * (2 * d)) % p + p - a % p) % p < w)
  have hsplit : F.card = F₀.card + F₁.card := by
    have heq : F = F₀.image (fun k => 2 * k) ∪ F₁.image (fun k => 2 * k + 1) := by
      ext u; simp only [F, F₀, F₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨hu, hur⟩
        by_cases hev : u % 2 = 0
        · left; refine ⟨u / 2, ⟨by omega, ?_⟩, by omega⟩
          rwa [show u / 2 * (2 * d) = u * d by
            rw [← Nat.mul_assoc, show u / 2 * 2 = u by omega]]
        · right; refine ⟨u / 2, ⟨by omega, ?_⟩, by omega⟩
          rwa [show x₀ + d + u / 2 * (2 * d) = x₀ + u * d by
            rw [← Nat.mul_assoc, show u / 2 * 2 = u - 1 by omega,
              show x₀ + d + (u - 1) * d = x₀ + ((u - 1) + 1) * d by
                rw [Nat.add_mul, one_mul]; omega,
              show u - 1 + 1 = u by omega]]
      · rintro (⟨k, ⟨hk, hkr⟩, rfl⟩ | ⟨k, ⟨hk, hkr⟩, rfl⟩)
        · exact ⟨by omega, by rwa [show 2 * k * d = k * (2 * d) by
            rw [Nat.mul_comm 2 k, Nat.mul_assoc]]⟩
        · exact ⟨by omega, by rwa [show x₀ + (2 * k + 1) * d = x₀ + d + k * (2 * d) by
            rw [Nat.add_mul, one_mul, Nat.mul_comm 2 k, Nat.mul_assoc]; omega]⟩
    have hdisj : Disjoint (F₀.image (fun k => 2 * k)) (F₁.image (fun k => 2 * k + 1)) :=
      Finset.disjoint_left.2 (fun u h0 h1 => by
        rcases Finset.mem_image.1 h0 with ⟨k₀, _, rfl⟩
        rcases Finset.mem_image.1 h1 with ⟨k₁, _, heq'⟩; omega)
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hb0 := ap_cyclic_arc_bounds (L := (L + 1) / 2) (a := a) (w := w)
    hp hd₂1 hd₂p (by omega) hd₂ x₀
  have hb1 := ap_cyclic_arc_bounds (L := L / 2) (a := a) (w := w)
    hp hd₂1 hd₂p (by omega) hd₂ (x₀ + d)
  rw [hsplit]
  exact ⟨Nat.add_le_add hb0.1 hb1.1, Nat.add_le_add hb0.2 hb1.2⟩

private lemma generic_upper_of_cert_c2 {p q s d₂ Lc₁ La₃ : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq2p : q < 2 * p)
    (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs3 : 3 ≤ s) (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    (hd₂1 : 1 ≤ d₂) (hd₂p : d₂ < p)
    (hd₂_eq : 2 * (q - p) = p - d₂ ∨ 2 * (q - p) = p + d₂)
    (hLc : 1 ≤ Lc₁ ∧ Lc₁ < (p + 1) / 2) (_hLa : 1 ≤ La₃ ∧ La₃ ≤ (p + 1) / 2)
    (hmC : (p + 1) / 2 - s + 1 ≤
      apLb p d₂ ((Lc₁ + 1) / 2) (p - s) + apLb p d₂ (Lc₁ / 2) (p - s))
    (hmA : (p + 1) / 2 - s + 1 ≤
      2 * (apLb p d₂ ((La₃ + 1) / 2) ((p - s) / 2) + apLb p d₂ (La₃ / 2) ((p - s) / 2)))
    (hmid : Lc₁ + La₃ ≤ (p + 1) / 2 + 1 ∨
      apUb p d₂ (La₃ / 2) ((q - p) / 2) + apUb p d₂ (La₃ / 2) (s - (q - p) / 2) +
        apUb p d₂ ((La₃ - 1) / 2) ((q - p) / 2) +
        apUb p d₂ ((La₃ - 1) / 2) (s - (q - p) / 2) + (Lc₁ - 1) < s) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hodd_p : p % 2 = 1 := prime_odd_of_ge hp (le_trans (leRfl rfl) hp5)
  have hsp : s ≤ p - 2 := by omega
  set d := q - p with hd_def
  set t := d / 2 with ht_def
  set g := (p - s) / 2 with hg_def
  have hd₂_mod : (2 * d) % p = d₂ ∨ (2 * d) % p = p - d₂ := by
    rcases hd₂_eq with h1 | h2
    · exact Or.inr (by rw [h1, Nat.mod_eq_of_lt (by omega)])
    · exact Or.inl (by rw [h2, show p + d₂ = d₂ + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hd₂p])
  have h2nd : (2 * (p - d)) % p = d₂ ∨ (2 * (p - d)) % p = p - d₂ := by
    rcases hd₂_eq with h1 | h2
    · exact Or.inl (by rw [show 2 * (p - d) = d₂ + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hd₂p])
    · exact Or.inr (by rw [show 2 * (p - d) = p - d₂ by omega, Nat.mod_eq_of_lt (by omega)])
  have hdg : d = q - p ∧ 2 * t = d ∧ 2 * g = p - s ∧ 2 * ((p + 1) / 2) = p + 1 ∧
      2 * ((p + s) / 2) = p + s ∧ 2 * ((q - s) / 2) = q - s := by omega
  clear hd₂_eq
  have hd₂_mod_h : holdProp _ := hd₂_mod; clear hd₂_mod
  have h2nd_h : holdProp _ := h2nd; clear h2nd
  have hmid_h : holdProp _ := hmid; clear hmid
  have harc : ∀ a₀ w L z₀ : ℕ, a₀ + w ≤ p →
      (Finset.range L).filter (fun u => a₀ ≤ (z₀ + u * d) % p ∧ (z₀ + u * d) % p < a₀ + w) =
        (Finset.range L).filter (fun u => ((z₀ + u * d) % p + p - a₀ % p) % p < w) := by
    intro a₀ w L z₀ haw; ext u; simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => mod_arc_iff_sub hp.pos haw (Nat.mod_lt _ hp.pos))
  refine generic_upper_of_ap_sum_lt hp hp5 hpq (by omega) hodd_q hodd_s hs3 hs_lo hs_hi ?_
  intro x₀ _ y₀ _ LA LC _ _ hsum
  dsimp only
  change ((Finset.range LA).filter (fun u =>
    let r := (x₀ + u * d) % p
    r < t ∨ (g + t ≤ r ∧ r < (p + s) / 2))).card +
    ((Finset.range LC).filter (fun v =>
      (p - (q - s) / 2 % p + p - (y₀ + v * d) % p) % p < s)).card < s
  set FA := (Finset.range LA).filter (fun u =>
    let r := (x₀ + u * d) % p
    r < t ∨ (g + t ≤ r ∧ r < (p + s) / 2))
  set FC := (Finset.range LC).filter (fun v =>
    (p - (q - s) / 2 % p + p - (y₀ + v * d) % p) % p < s)
  clear hd_def ht_def hg_def; clear_value d t g
  have hFA_L : FA.card ≤ LA :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
  have hFC_L : FC.card ≤ LC :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
  have hcb : s < p ∧ d ≤ p ∧ LA ≤ p ∧ LC ≤ p ∧ t ≤ s ∧ t + g ≤ (p + s) / 2 ∧
      (p + s) / 2 + g = p ∧ g + t + (s - t) = (p + s) / 2 := by
    clear * - hp5 hpq hq2p hsp hs_lo hodd_p hodd_q hdg hsum; omega
  by_cases hz1 : Lc₁ ≤ LC
  · let a := (q - s) / 2 % p
    let FC' := (Finset.range LC).filter (fun v => s ≤ (p - a + p - (y₀ + v * d) % p) % p)
    have hCsum : FC.card + FC'.card = LC := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.2 (fun _ _ h1 h2 => Nat.not_lt_of_ge h2 h1))]
      have hun : FC ∪ FC' = Finset.range LC := by
        ext v; simp only [FC, FC', a, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hv =>
          if hc : (p - (q - s) / 2 % p + p - (y₀ + v * d) % p) % p < s then Or.inl ⟨hv, hc⟩
          else Or.inr ⟨hv, Nat.le_of_not_lt hc⟩⟩
      rw [hun, Finset.card_range]
    have heq' : FC' = (Finset.range LC).filter (fun v =>
        ((p - a + p - y₀ % p + v * (p - d)) % p + p - s % p) % p < p - s) := by
      ext v; simp only [FC', Finset.mem_filter]
      refine and_congr_right (fun _ => ?_)
      have hlt := Nat.mod_lt (p - a + p - (y₀ + v * d) % p) hp.pos
      have hiff := mod_arc_iff_sub (a₀ := s) (w := p - s) hp.pos
        (by clear * - hcb; omega) hlt
      rw [← neg_shift_ap_mod_eq hp.pos (Nat.mod_lt _ hp.pos) hcb.2.1, ← hiff]
      exact ⟨fun h => ⟨h, by rw [Nat.add_sub_of_le (Nat.le_of_lt hcb.1)]; exact hlt⟩, And.left⟩
    have hFC'_ge : apLb p d₂ ((Lc₁ + 1) / 2) (p - s) + apLb p d₂ (Lc₁ / 2) (p - s) ≤ FC'.card := by
      rw [heq']
      exact (Nat.add_le_add (apLb_mono_L (Nat.div_le_div_right (Nat.add_le_add_right hz1 1)))
        (apLb_mono_L (Nat.div_le_div_right hz1))).trans
        (parity_split_ap_bounds (a := s) hp hd₂1 hd₂p hcb.2.2.2.1 h2nd_h (p - a + p - y₀ % p)).1
    have hFC'_lb : (p + 1) / 2 - s + 1 ≤ FC'.card := hmC.trans hFC'_ge
    generalize (p + 1) / 2 = ph at hsum hFC'_lb
    clear * - hFA_L hCsum hsum hFC'_lb; omega
  · by_cases hz3 : La₃ ≤ LA
    · let G₁ := (Finset.range LA).filter (fun u => t ≤ (x₀ + u * d) % p ∧ (x₀ + u * d) % p < t + g)
      let G₂ := (Finset.range LA).filter (fun u =>
        (p + s) / 2 ≤ (x₀ + u * d) % p ∧ (x₀ + u * d) % p < (p + s) / 2 + g)
      have hsumA : FA.card + G₁.card + G₂.card ≤ LA := by
        have hd12 : Disjoint G₁ G₂ := Finset.disjoint_filter.2
          (fun _ _ a b => Nat.not_lt_of_ge (le_trans hcb.2.2.2.2.2.1 b.1) a.2)
        have hdFG : Disjoint FA (G₁ ∪ G₂) := Finset.disjoint_left.2 (fun u hf hg => by
          have hf' := (Finset.mem_filter.1 hf).2
          rcases Finset.mem_union.1 hg with h1 | h2
          · have h1' := (Finset.mem_filter.1 h1).2; clear * - hf' h1'; omega
          · have h2' := (Finset.mem_filter.1 h2).2; clear * - hf' h2' hcb; omega)
        rw [Nat.add_assoc, ← Finset.card_union_of_disjoint hd12,
          ← Finset.card_union_of_disjoint hdFG]
        exact (Finset.card_le_card (fun u hu => by
          rcases Finset.mem_union.1 hu with hf | hg
          · exact (Finset.mem_filter.1 hf).1
          · rcases Finset.mem_union.1 hg with h1 | h2
            · exact (Finset.mem_filter.1 h1).1
            · exact (Finset.mem_filter.1 h2).1)).trans (by rw [Finset.card_range])
      have hG1 : apLb p d₂ ((La₃ + 1) / 2) g + apLb p d₂ (La₃ / 2) g ≤ G₁.card := by
        dsimp only [G₁]; rw [harc t g LA x₀ (by clear * - hcb; omega)]
        exact (Nat.add_le_add (apLb_mono_L (Nat.div_le_div_right (Nat.add_le_add_right hz3 1)))
          (apLb_mono_L (Nat.div_le_div_right hz3))).trans
          (parity_split_ap_bounds (a := t) hp hd₂1 hd₂p hcb.2.2.1 hd₂_mod_h x₀).1
      have hG2 : apLb p d₂ ((La₃ + 1) / 2) g + apLb p d₂ (La₃ / 2) g ≤ G₂.card := by
        dsimp only [G₂]; rw [harc ((p + s) / 2) g LA x₀ (le_of_eq hcb.2.2.2.2.2.2.1)]
        exact (Nat.add_le_add (apLb_mono_L (Nat.div_le_div_right (Nat.add_le_add_right hz3 1)))
          (apLb_mono_L (Nat.div_le_div_right hz3))).trans
          (parity_split_ap_bounds (a := (p + s) / 2) hp hd₂1 hd₂p hcb.2.2.1 hd₂_mod_h x₀).1
      have hG_lb : (p + 1) / 2 - s + 1 ≤ G₁.card + G₂.card :=
        hmA.trans ((Nat.two_mul _).le.trans (Nat.add_le_add hG1 hG2))
      generalize (p + 1) / 2 = ph at hsum hG_lb
      clear * - hFC_L hsumA hsum hG_lb; omega
    · rcases hmid_h with h2z | h3z
      · clear * - hFA_L hFC_L hz1 hz3 hsum h2z; omega
      · have hLA' : LA ≤ La₃ - 1 := by clear * - hz3; omega
        have hLA'' : LA + 1 ≤ La₃ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hz3)
        let A₁ := (Finset.range LA).filter (fun u =>
          0 ≤ (x₀ + u * d) % p ∧ (x₀ + u * d) % p < 0 + t)
        let A₂ := (Finset.range LA).filter (fun u =>
          g + t ≤ (x₀ + u * d) % p ∧ (x₀ + u * d) % p < (g + t) + (s - t))
        have hsub : FA ⊆ A₁ ∪ A₂ := fun u hu => by
          rcases Finset.mem_filter.1 hu with ⟨huL, c1 | c2⟩
          · exact Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨huL, Nat.zero_le _, by rwa [zero_add]⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨huL, c2.1, by rw [hcb.2.2.2.2.2.2.2]; exact c2.2⟩)
        have h1 : A₁.card ≤ apUb p d₂ (La₃ / 2) t + apUb p d₂ ((La₃ - 1) / 2) t := by
          dsimp only [A₁]; rw [harc 0 t LA x₀ (by clear * - hcb; omega)]
          exact (parity_split_ap_bounds (a := 0) hp hd₂1 hd₂p hcb.2.2.1 hd₂_mod_h x₀).2.trans
            (Nat.add_le_add (apUb_mono_L hp.pos hd₂1 (Nat.div_le_div_right hLA''))
              (apUb_mono_L hp.pos hd₂1 (Nat.div_le_div_right hLA')))
        have h2 : A₂.card ≤ apUb p d₂ (La₃ / 2) (s - t) + apUb p d₂ ((La₃ - 1) / 2) (s - t) := by
          dsimp only [A₂]; rw [harc (g + t) (s - t) LA x₀ (by clear * - hcb; omega)]
          exact (parity_split_ap_bounds (a := g + t) hp hd₂1 hd₂p hcb.2.2.1 hd₂_mod_h x₀).2.trans
            (Nat.add_le_add (apUb_mono_L hp.pos hd₂1 (Nat.div_le_div_right hLA''))
              (apUb_mono_L hp.pos hd₂1 (Nat.div_le_div_right hLA')))
        have hFA_ub := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add h1 h2))
        have hFA_sum : FA.card + (Lc₁ - 1) < s := by
          refine Nat.lt_of_le_of_lt (Nat.add_le_add_right hFA_ub _) ?_
          have h3z' : apUb p d₂ (La₃ / 2) t + apUb p d₂ (La₃ / 2) (s - t) +
              apUb p d₂ ((La₃ - 1) / 2) t + apUb p d₂ ((La₃ - 1) / 2) (s - t) +
              (Lc₁ - 1) < s := h3z
          exact Nat.lt_of_le_of_lt (le_of_eq (by ac_rfl)) h3z'
        clear * - hFC_L hz1 hFA_sum; omega

/-- Small-divisor non-primality helper for excluding composite `(p, q)` in finite gaps. -/
private lemma prime_not_dvd_small {n k : ℕ} (hn : n.Prime) (hk : 2 ≤ k) (hkn : k < n) :
    n % k ≠ 0 := by
  intro h0
  rcases hn.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega

/-- Monotonicity of the direct `C1` inequality in `s` at fixed `(p, d, K₂, KC)`: when
`K₂ + KC ≤ p` and `t < s₀ ≤ s`, checking `C1` at `s₀` yields `C1` at `s`. -/
private lemma c1a_of_s_ge {p d h t s s₀ K₂ KC : ℕ}
    (hts : t < s₀) (hs : s₀ ≤ s) (hKp : K₂ + KC ≤ p)
    (h0 : (1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s₀ - t - 1 + p) +
      KC * (s₀ - 1 + p) < p * s₀) :
    (1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s := by
  have hgain : (K₂ + KC) * (s - s₀) ≤ p * (s - s₀) := Nat.mul_le_mul_right (s - s₀) hKp
  rw [Nat.add_mul] at hgain
  have hps : p * s = p * s₀ + p * (s - s₀) := by
    rw [← Nat.mul_add, show s₀ + (s - s₀) = s by omega]
  have hk2 : K₂ * (s - t - 1 + p) = K₂ * (s₀ - t - 1 + p) + K₂ * (s - s₀) := by
    rw [← Nat.mul_add, show s₀ - t - 1 + p + (s - s₀) = s - t - 1 + p by omega]
  have hkC : KC * (s - 1 + p) = KC * (s₀ - 1 + p) + KC * (s - s₀) := by
    rw [← Nat.mul_add, show s₀ - 1 + p + (s - s₀) = s - 1 + p by omega]
  rw [hps, hk2, hkC]; omega

/-- Polynomial bound closing the asymptotic `K₂ ≥ 4` regime of `verify_cert_c1_region`. -/
private lemma cert_c1_k2_ge_four {p d h t s K₂ KC : ℕ}
    (hp5 : 5 ≤ p) (hd8 : 8 ≤ d) (h2t : 2 * t = d) (h2h : 2 * (h - 2) = p - 3)
    (h19d : 19 * d + 10 ≤ 2 * p) (hs_hi : 3 * s ≤ p + d - 2) (hs_lo : p + d ≤ 3 * s + 4)
    (hs4 : 3 * d < s - t)
    (hnot_sm : ¬ ((d = 8 ∧ p ≤ 184) ∨ (d = 10 ∧ p ≤ 146) ∨ (d = 12 ∧ p ≤ 136)))
    (hdK2 : d * K₂ ≤ s - t - 1 + d) (hdKC : d * KC ≤ s - 1 + d) :
    (1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s := by
  suffices hmul2 :
      2 * d * ((1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) +
        KC * (s - 1 + p)) < 2 * d * (p * s) from
    (Nat.mul_lt_mul_left (show 0 < 2 * d by omega)).1 hmul2
  have ht1 : 2 * d * ((1 + K₂) * d * (h - 2)) ≤ d * ((s - t - 1 + 2 * d) * (p - 3)) := by
    have heq : 2 * d * ((1 + K₂) * d * (h - 2)) = d * ((d + d * K₂) * (p - 3)) := by
      rw [← h2h, Nat.add_mul 1 K₂ d, one_mul, Nat.mul_comm K₂ d]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [heq]; exact Nat.mul_le_mul_left d (Nat.mul_le_mul_right (p - 3) (by omega))
  have ht2 : 2 * d * (K₂ * (s - t - 1 + p)) ≤ 2 * ((s - t - 1 + d) * (s - t - 1 + p)) := by
    rw [Nat.mul_assoc 2 d, ← Nat.mul_assoc d K₂]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hdK2)
  have ht3 : 2 * d * (KC * (s - 1 + p)) ≤ 2 * ((s - 1 + d) * (s - 1 + p)) := by
    rw [Nat.mul_assoc 2 d, ← Nat.mul_assoc d KC]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hdKC)
  suffices hpoly : d * ((s - t - 1 + 2 * d) * (p - 3)) + 2 * d * (t - 1 + p) +
      2 * ((s - t - 1 + d) * (s - t - 1 + p)) + 2 * ((s - 1 + d) * (s - 1 + p)) <
      2 * d * (p * s) by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 le_rfl) ht2) ht3)
      hpoly
  clear ht1 ht2 ht3 hdK2 hdKC
  have hterm1' : d * ((s - t - 1 + 2 * d) * (p - 3)) ≤ d * (p * s) + 3 * (t * (d * p)) := by
    have h2 := Nat.mul_le_mul_left d
      (Nat.mul_le_mul (show s - t - 1 + 2 * d ≤ s + 3 * t by omega) (show p - 3 ≤ p by omega))
    have hr : d * ((s + 3 * t) * p) = d * (p * s) + 3 * (t * (d * p)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm s p]
      congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rwa [hr] at h2
  have h23 : 2 * ((s - t - 1 + d) * (s - t - 1 + p)) + 2 * ((s - 1 + d) * (s - 1 + p)) ≤
      4 * ((s + d) * (s + p)) := by
    have h1 := Nat.mul_le_mul (show s - t - 1 + d ≤ s + d by omega)
      (show s - t - 1 + p ≤ s + p by omega)
    have h2 := Nat.mul_le_mul (show s - 1 + d ≤ s + d by omega) (show s - 1 + p ≤ s + p by omega)
    omega
  suffices hclean : 3 * (d * (d * p)) + 4 * (d * (t + p)) + 8 * ((s + d) * (s + p)) <
      2 * (d * (p * s)) by
    have h2td : 2 * (3 * (t * (d * p))) = 3 * (d * (d * p)) := by
      rw [← h2t]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have h2dps : 2 * d * (p * s) = 2 * (d * (p * s)) := Nat.mul_assoc _ _ _
    have h2tp : 2 * (2 * d * (t - 1 + p)) ≤ 4 * (d * (t + p)) := by
      rw [Nat.mul_assoc 2 d, ← Nat.mul_assoc 2 2]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left d (by omega))
    omega
  clear hterm1' h23
  have hprod9 : 9 * ((s + d) * (s + p)) ≤ 4 * (p * p) + 17 * (d * p) + 4 * (d * d) := by
    have hm := Nat.mul_le_mul (show 3 * (s + d) ≤ p + 4 * d by omega)
      (show 3 * (s + p) ≤ 4 * p + d by omega)
    have hl : 3 * (s + d) * (3 * (s + p)) = 9 * ((s + d) * (s + p)) := by
      rw [show (9 : ℕ) = 3 * 3 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hr : (p + 4 * d) * (4 * p + d) = 4 * (p * p) + 17 * (d * p) + 4 * (d * d) := by
      have hp4 : p * (4 * p) = 4 * (p * p) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p 4, Nat.mul_assoc]
      have hd4 : 4 * d * (4 * p) = 16 * (d * p) := by
        rw [show (16 : ℕ) = 4 * 4 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hp4, Nat.mul_comm p d, hd4, Nat.mul_assoc 4 d d]
      omega
    rwa [hl, hr] at hm
  have hrhs_lb : 2 * (d * (p * p)) + 2 * (d * (d * p)) ≤ 6 * (d * (p * s)) + 8 * (d * p) := by
    have h2 := Nat.mul_le_mul_left (2 * (d * p)) hs_lo
    rw [Nat.mul_add, Nat.mul_add,
      show 2 * (d * p) * p = 2 * (d * (p * p)) by simp only [Nat.mul_assoc],
      show 2 * (d * p) * d = 2 * (d * (d * p)) by simp only [Nat.mul_assoc, Nat.mul_comm p d],
      show 2 * (d * p) * (3 * s) = 6 * (d * (p * s)) by
        rw [show (6 : ℕ) = 2 * 3 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm],
      show 2 * (d * p) * 4 = 8 * (d * p) by
        rw [Nat.mul_comm _ 4, ← Nat.mul_assoc]] at h2
    exact h2
  have hd_t : 2 * (d * (t + p)) = d * d + 2 * (d * p) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 d t, Nat.mul_comm 2 d, Nat.mul_assoc d 2 t, h2t]
  suffices hlin : 21 * (d * (d * p)) + 32 * (p * p) + 196 * (d * p) + 50 * (d * d) <
      6 * (d * (p * p)) by clear * - hlin hprod9 hrhs_lb hd_t; omega
  clear hprod9 hrhs_lb hd_t hs_hi hs_lo hs4 h2h
  by_cases hd14 : 14 ≤ d
  · have hddp : 19 * (d * (d * p)) ≤ 2 * (d * (p * p)) := by
      have hm := Nat.mul_le_mul_right (d * p) (show 19 * d ≤ 2 * p by omega)
      rwa [show 19 * d * (d * p) = 19 * (d * (d * p)) by simp only [Nat.mul_assoc],
        show 2 * p * (d * p) = 2 * (d * (p * p)) by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]] at hm
    have hpp14 : 14 * (p * p) ≤ d * (p * p) := Nat.mul_le_mul_right _ hd14
    have hdp138 : 138 * (d * p) ≤ d * (p * p) := by
      have hm := Nat.mul_le_mul_left d (Nat.mul_le_mul_right p (show 138 ≤ p by omega))
      rwa [← Nat.mul_assoc, Nat.mul_comm d 138, Nat.mul_assoc] at hm
    have hdd9 : 9 * (d * d) ≤ d * p := by
      have hm := Nat.mul_le_mul_left d (show 9 * d ≤ p by omega)
      rwa [← Nat.mul_assoc, Nat.mul_comm d 9, Nat.mul_assoc] at hm
    have hpos : 0 < d * (p * p) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    clear * - hddp hpp14 hdp138 hdd9 hpos; omega
  · have hd_cases : (d = 12 ∧ 137 ≤ p) ∨ (d = 10 ∧ 147 ≤ p) ∨ (d = 8 ∧ 185 ≤ p) := by omega
    rcases hd_cases with ⟨rfl, hple⟩ | ⟨rfl, hple⟩ | ⟨rfl, hple⟩
    · have hsq : 137 * p ≤ p * p := Nat.mul_le_mul_right p hple
      clear * - hple hsq; omega
    · have hsq : 147 * p ≤ p * p := Nat.mul_le_mul_right p hple
      clear * - hple hsq; omega
    · have hsq : 185 * p ≤ p * p := Nat.mul_le_mul_right p hple
      clear * - hple hsq; omega

/-- Finite-box companion closing `K₂ ≥ 4` on `d ∈ {8, 10, 12}` below the polynomial cutoffs. -/
private def checkC1Box (d t p₀ k c s₀ s₁ : ℕ) : Bool :=
  Nat.ble (t + 1) s₀ && Nat.ble ((k - 1) * d) (s₀ - t - 1) &&
    Nat.ble (s₁ - t) (k * d) && Nat.ble ((c - 1) * d) (s₀ - 1) &&
    Nat.ble s₁ (c * d) && Nat.ble (k + c) p₀ &&
    Nat.ble ((1 + k) * d + 2 * (1 + k + c) + 1) (2 * s₀) &&
    Nat.ble (2 * (t - 1 + k * (s₀ - t - 1) + c * (s₀ - 1)) + 1)
      (p₀ * (2 * s₀ - ((1 + k) * d + 2 * (1 + k + c))) + 3 * (1 + k) * d)

private lemma c1_box_step {p d h t s K₂ KC : ℕ} (p₀ k c s₀ s₁ : ℕ)
    (hchk : checkC1Box d t p₀ k c s₀ s₁ = true)
    (h2h : 2 * h = p + 1) (hp₀ : p₀ ≤ p) (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁)
    (hK2 : K₂ = (s - t - 1) / d + 1) (hKC : KC = (s - 1) / d + 1) :
    (1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s := by
  simp only [checkC1Box, Bool.and_eq_true, Nat.ble_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨ht, a1⟩, a2⟩, b1⟩, b2⟩, hkc⟩, hpos⟩, hineq⟩
  have hk0 : 1 ≤ k := Nat.pos_of_ne_zero (fun z => by subst z; clear * - ht hs₀ hs₁ a2; omega)
  have hc0 : 1 ≤ c := Nat.pos_of_ne_zero (fun z => by subst z; clear * - ht hs₀ hs₁ b2; omega)
  have ek : K₂ = k := by
    rw [hK2, Nat.div_eq_of_lt_le (le_trans a1 (by clear * - hs₀; omega))
      (by rw [Nat.sub_add_cancel hk0]; clear * - ht hs₀ hs₁ a2; omega), Nat.sub_add_cancel hk0]
  have ec : KC = c := by
    rw [hKC, Nat.div_eq_of_lt_le (le_trans b1 (by clear * - hs₀; omega))
      (by rw [Nat.sub_add_cancel hc0]; clear * - ht hs₀ hs₁ b2; omega), Nat.sub_add_cancel hc0]
  rw [ek, ec]
  refine c1a_of_s_ge ht hs₀ (le_trans hkc hp₀) ?_
  have hpmul : p₀ * (2 * s₀ - ((1 + k) * d + 2 * (1 + k + c))) ≤
      p * (2 * s₀ - ((1 + k) * d + 2 * (1 + k + c))) := Nat.mul_le_mul_right _ hp₀
  have hdist : p * (2 * s₀ - ((1 + k) * d + 2 * (1 + k + c))) +
      p * ((1 + k) * d + 2 * (1 + k + c)) = 2 * (p * s₀) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hpos), Nat.mul_left_comm]
  have hsplit : p * ((1 + k) * d + 2 * (1 + k + c)) =
      (1 + k) * d * p + 2 * p + 2 * (k * p) + 2 * (c * p) := by
    rw [Nat.mul_add, Nat.mul_comm p ((1 + k) * d), ← Nat.mul_assoc p 2, Nat.mul_comm p 2,
      Nat.mul_assoc 2 p, Nat.mul_add p, Nat.mul_add p, Nat.mul_one, Nat.mul_add 2, Nat.mul_add 2,
      Nat.mul_comm p k, Nat.mul_comm p c, ← Nat.add_assoc, ← Nat.add_assoc]
  have hdh : 2 * ((1 + k) * d * (h - 2)) + 3 * (1 + k) * d = (1 + k) * d * p := by
    have hp3 : 3 ≤ p := by clear * - hk0 hc0 hkc h2h hp₀; omega
    rw [← Nat.mul_assoc 2, Nat.mul_comm 2 ((1 + k) * d), Nat.mul_assoc ((1 + k) * d) 2,
      show 2 * (h - 2) = p - 3 by clear * - h2h hp3; omega, Nat.mul_sub,
      show 3 * (1 + k) * d = (1 + k) * d * 3 by
        rw [Nat.mul_assoc, Nat.mul_comm 3, Nat.mul_assoc],
      Nat.sub_add_cancel (Nat.mul_le_mul_left _ hp3)]
  rw [Nat.mul_add k, Nat.mul_add c]
  clear * - hineq hpmul hdist hsplit hdh; omega

private lemma cert_c1_k2_ge_four_fin {p q d h t s K₂ KC : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hodd_p : p % 2 = 1) (hodd_s : s % 2 = 1)
    (hq_eq : q = p + d) (hq3 : q % 3 ≠ 0) (h2t : 2 * t = d) (h2h : 2 * h = p + 1)
    (hs_eq : 3 * s = p + d - 2 ∨ 3 * s = p + d - 4) (hs4 : 3 * d < s - t)
    (hK2 : K₂ = (s - t - 1) / d + 1) (hKC : KC = (s - 1) / d + 1)
    (hsm : (d = 8 ∧ p ≤ 184) ∨ (d = 10 ∧ p ≤ 146) ∨ (d = 12 ∧ p ≤ 136)) :
    (1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s := by
  rcases hsm with ⟨rfl, hple⟩ | ⟨rfl, hple⟩ | ⟨rfl, hple⟩
  · have ht4 : t = 4 := by omega
    subst ht4
    by_cases hp109 : 109 ≤ p
    · have hsb : 39 ≤ s ∧ s ≤ 63 := by clear * - hp109 hple hodd_s hs_eq; omega
      by_cases c1 : s ≤ 40
      · exact c1_box_step 109 5 5 39 40 rfl h2h hp109 hsb.1 c1 hK2 hKC
      · by_cases c2 : s ≤ 44
        · exact c1_box_step 109 5 6 41 44 rfl h2h hp109 (by omega) c2 hK2 hKC
        · by_cases c3 : s ≤ 48
          · exact c1_box_step 109 6 6 45 48 rfl h2h hp109 (by omega) c3 hK2 hKC
          · by_cases c4 : s ≤ 52
            · exact c1_box_step 109 6 7 49 52 rfl h2h hp109 (by omega) c4 hK2 hKC
            · by_cases c5 : s ≤ 56
              · exact c1_box_step 109 7 7 53 56 rfl h2h hp109 (by omega) c5 hK2 hKC
              · by_cases c6 : s ≤ 60
                · exact c1_box_step 109 7 8 57 60 rfl h2h hp109 (by omega) c6 hK2 hKC
                · exact c1_box_step 109 8 8 61 63 rfl h2h hp109 (by omega) hsb.2 hK2 hKC
    · have hs29 : 29 ≤ s ∧ 81 ≤ p := by clear * - hs4 hodd_s hodd_p hs_eq; omega
      have hq81 : 81 ≤ q := by rw [hq_eq]; exact le_trans hs29.2 (Nat.le_add_right _ _)
      have hnp3 : p % 3 ≠ 0 :=
        prime_not_dvd_small hp (k := 3) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hs29.2)
      have hnp5 : p % 5 ≠ 0 :=
        prime_not_dvd_small hp (k := 5) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hs29.2)
      have hnq5 : q % 5 ≠ 0 :=
        prime_not_dvd_small hq (k := 5) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hq81)
      have hnq7 : q % 7 ≠ 0 :=
        prime_not_dvd_small hq (k := 7) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hq81)
      have hp3' : p % 3 = 2 := by rw [hq_eq, Nat.add_mod] at hq3; clear * - hnp3 hq3; omega
      set j := (p - 83) / 6
      have hpj : p = 83 + 6 * j ∧ j ≤ 4 := by clear * - hs29 hp109 hodd_p hp3'; omega
      clear_value j
      have h2cases : (p = 89 ∧ s = 31) ∨ (p = 101 ∧ s = 35) := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by clear * - hpj; omega) with
          rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hnq7 (by rw [hq_eq, hpj.1]))
        · exact Or.inl ⟨hpj.1, by have e := hpj.1; clear * - e hodd_s hs_eq; omega⟩
        · exact False.elim (hnp5 (by rw [hpj.1]))
        · exact Or.inr ⟨hpj.1, by have e := hpj.1; clear * - e hodd_s hs_eq; omega⟩
        · exact False.elim (hnq5 (by rw [hq_eq, hpj.1]))
      rcases h2cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c1_box_step 89 4 4 31 31 rfl h2h le_rfl le_rfl le_rfl hK2 hKC
      · exact c1_box_step 101 4 5 35 35 rfl h2h le_rfl le_rfl le_rfl hK2 hKC
  · have ht5 : t = 5 := by omega
    subst ht5
    have hsb : 37 ≤ s ∧ s ≤ 51 ∧ 103 ≤ p := by clear * - hs4 hple hodd_p hodd_s hs_eq; omega
    by_cases c1 : s ≤ 40
    · exact c1_box_step 103 4 4 37 40 rfl h2h hsb.2.2 hsb.1 c1 hK2 hKC
    · by_cases c2 : s ≤ 45
      · exact c1_box_step 103 4 5 41 45 rfl h2h hsb.2.2 (by omega) c2 hK2 hKC
      · by_cases c3 : s ≤ 50
        · exact c1_box_step 103 5 5 47 50 rfl h2h hsb.2.2 (by omega) c3 hK2 hKC
        · exact c1_box_step 103 5 6 51 51 rfl h2h hsb.2.2 (by omega) hsb.2.1 hK2 hKC
  · have ht6 : t = 6 := by omega
    subst ht6
    have hsb : 43 ≤ s ∧ s ≤ 48 ∧ 119 ≤ p := by clear * - hs4 hple hodd_p hodd_s hs_eq; omega
    exact c1_box_step 119 4 4 43 48 rfl h2h hsb.2.2 hsb.1 hsb.2.1 hK2 hKC

/-- Helper for the `K₂ = 3` slice of `verify_cert_c1_region`. -/
private lemma verify_cert_c1_k2_three {p q d h t s K₂ KC : ℕ}
    (hodd_p : p % 2 = 1) (hodd_s : s % 2 = 1)
    (hbasics : 8 ≤ d ∧ q = p + d ∧ 2 * t = d ∧ 2 * h = p + 1 ∧ 2 * (h - 2) = p - 3 ∧
      31 ≤ p ∧ t < s)
    (hs_eq : 3 * s = q - 2 ∨ 3 * s = q - 4) (hs_hi : 3 * s ≤ p + d - 2)
    (h2 : ¬ s - t ≤ 2 * d) (h3 : s - t ≤ 3 * d)
    (hk2 : K₂ = 3) (hKC_eq : ∀ k : ℕ, k * d ≤ s - 1 → s - 1 < (k + 1) * d → KC = k + 1)
    (hdh2 : 2 * (d * (h - 2)) = d * p - 3 * d) (hdple : 3 * d ≤ d * p)
    (hnp3 : p % 3 ≠ 0) (hnp5 : p % 5 ≠ 0) (hnq5 : q % 5 ≠ 0)
    (hnot59 : ¬ (p = 59 ∧ q = 67)) (hnot71 : ¬ (p = 71 ∧ q = 79))
    (hnot73 : ¬ (p = 73 ∧ q = 83)) :
    (1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s := by
  have hfin : ∀ d₀ t₀ s₀ c : ℕ, d = d₀ → t₀ * 2 = d₀ → t₀ < s₀ → s₀ ≤ s → 3 + c ≤ p →
      4 * d₀ * (h - 2) + (t₀ - 1 + p) + 3 * (s₀ - t₀ - 1 + p) + c * (s₀ - 1 + p) < p * s₀ →
      (1 + 3) * d * (h - 2) + (t - 1 + p) + 3 * (s - t - 1 + p) + c * (s - 1 + p) < p * s := by
    intro d₀ t₀ s₀ c ed et a1 a2 a3 h0
    have et' : t = t₀ := by clear * - hbasics ed et; omega
    rw [ed, et']; exact c1a_of_s_ge a1 a2 a3 h0
  by_cases hkc3 : s ≤ 3 * d
  · have hkc : KC = 3 :=
      hKC_eq 2 (by clear * - h2 hbasics; omega) (by clear * - hkc3 hbasics; omega)
    rw [hk2, hkc]
    by_cases hd16 : 16 ≤ d
    · have hps : 5 * (d * p) + 2 * p ≤ 2 * (p * s) := by
        have hm := Nat.mul_le_mul_left p (show 5 * d + 2 ≤ 2 * s by clear * - h2 hbasics; omega)
        rwa [Nat.mul_add, ← Nat.mul_assoc p 5 d, Nat.mul_comm p 5, Nat.mul_assoc 5 p d,
          Nat.mul_comm p d, Nat.mul_left_comm p 2 s, Nat.mul_comm p 2] at hm
      have h16p : 16 * p ≤ d * p := Nat.mul_le_mul_right p hd16
      rw [show (1 + 3) * d * (h - 2) = 4 * (d * (h - 2)) by rw [Nat.mul_assoc]]
      clear * - hps h16p hdh2 hdple hs_hi hbasics; omega
    · have hd_c : d = 14 ∨ d = 12 ∨ d = 10 ∨ d = 8 := by clear * - hd16 hbasics; omega
      rcases hd_c with hd' | hd' | hd' | hd'
      · have hs0 : 37 ≤ s := by clear * - hd' h2 hodd_s hbasics; omega
        exact hfin 14 7 37 3 hd' rfl (leRfl rfl) hs0
          (by clear * - hbasics; omega) (by clear * - hd' hs0 hs_hi hbasics; omega)
      · have hne : p ≠ 83 ∧ p ≠ 85 :=
          ⟨fun e => hnq5 (by clear * - e hd' hbasics; omega),
           fun e => hnp5 (e ▸ rfl)⟩
        have hs0 : 33 ≤ s := by clear * - hd' h2 hodd_s hs_eq hbasics hne; omega
        exact hfin 12 6 33 3 hd' rfl (leRfl rfl) hs0
          (by clear * - hbasics; omega) (by clear * - hd' hs0 hs_hi hbasics; omega)
      · have hne : p ≠ 73 ∧ p ≠ 75 :=
          ⟨fun e => hnot73 ⟨e, by clear * - e hd' hbasics; omega⟩,
           fun e => hnp3 (e ▸ rfl)⟩
        have hs0 : 29 ≤ s := by clear * - hd' h2 hodd_s hs_eq hbasics hne; omega
        exact hfin 10 5 29 3 hd' rfl (leRfl rfl) hs0
          (by clear * - hbasics; omega) (by clear * - hd' hs0 hs_hi hbasics; omega)
      · exfalso
        have hp2 : p = 59 ∨ p = 65 := by
          clear * - hd' h2 hkc3 hodd_p hodd_s hs_eq hbasics hnp3; omega
        rcases hp2 with rfl | rfl
        · exact hnot59 ⟨rfl, by rw [hbasics.2.1, hd']⟩
        · exact hnp5 rfl
  · have hkc : KC = 4 :=
      hKC_eq 3 (by clear * - hkc3; omega) (by clear * - h3 hbasics; omega)
    rw [hk2, hkc]
    by_cases hd10 : 10 ≤ d
    · have hps : 3 * (d * p) + p ≤ p * s := by
        have hm := Nat.mul_le_mul_left p (show 3 * d + 1 ≤ s by clear * - hkc3; omega)
        rwa [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 3,
          Nat.mul_assoc, Nat.mul_comm p d] at hm
      have h10p : 10 * p ≤ d * p := Nat.mul_le_mul_right p hd10
      rw [show (1 + 3) * d * (h - 2) = 4 * (d * (h - 2)) by rw [Nat.mul_assoc]]
      clear * - hps h10p hdh2 hdple hs_hi hbasics; omega
    · have hd8' : d = 8 := by clear * - hd10 hbasics; omega
      have hne : p ≠ 69 ∧ p ≠ 71 :=
        ⟨fun e => hnp3 (e ▸ rfl),
         fun e => hnot71 ⟨e, by clear * - e hd8' hbasics; omega⟩⟩
      have hs0 : 27 ≤ s := by clear * - hd8' hkc3 hodd_s hs_eq hbasics hne; omega
      exact hfin 8 4 27 4 hd8' rfl (by omega) hs0
        (by clear * - hbasics; omega) (by clear * - hd8' hs0 hs_hi hbasics; omega)

/-- Arithmetic verification of Certificate C1 across `8 ≤ d`, `2 * d + 15 ≤ p` (excluding
`(59, 67)`, `(71, 79)`, and `(73, 83)`). -/
private lemma verify_cert_c1_region {p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hq3 : q % 3 ≠ 0)
    (hd8 : p + 8 ≤ q) (h2d : 2 * (q - p) + 15 ≤ p)
    (hs_eq : 3 * s = q - 2 ∨ 3 * s = q - 4) (hodd_s : s % 2 = 1)
    (hnot59 : ¬ (p = 59 ∧ q = 67)) (hnot71 : ¬ (p = 71 ∧ q = 79))
    (hnot73 : ¬ (p = 73 ∧ q = 83)) :
    let h := (p + 1) / 2
    let d := q - p
    let t := d / 2
    let K₂ := (s - t - 1) / d + 1
    let KC := (s - 1) / d + 1
    ((1 + K₂) * d * (h - 2) + (t - 1 + p) + K₂ * (s - t - 1 + p) + KC * (s - 1 + p) < p * s) ∨
    (d < s - t ∧
      max 2 KC * d * (h - 2) + (t - 1 + p) + (d - 1 + p) + p * (s - t - d) +
        KC * (s - 1 + p) < p * s) := by
  dsimp only
  set h := (p + 1) / 2
  set d := q - p
  set t := d / 2
  set K₂ := (s - t - 1) / d + 1 with hK2_def
  set KC := (s - 1) / d + 1 with hKC_def
  have hK2_eq : ∀ k : ℕ, k * d ≤ s - t - 1 → s - t - 1 < (k + 1) * d → K₂ = k + 1 :=
    fun k a b => congrArg (· + 1) (Nat.div_eq_of_lt_le a b)
  have hKC_eq : ∀ k : ℕ, k * d ≤ s - 1 → s - 1 < (k + 1) * d → KC = k + 1 :=
    fun k a b => congrArg (· + 1) (Nat.div_eq_of_lt_le a b)
  have hbasics : 8 ≤ d ∧ q = p + d ∧ 2 * t = d ∧ 2 * h = p + 1 ∧ 2 * (h - 2) = p - 3 ∧
      31 ≤ p ∧ t < s := by clear * - hodd_p hodd_q hd8 h2d hs_eq; omega
  clear_value h d t K₂ KC
  have hq31 : 31 ≤ q := by
    rw [hbasics.2.1]; exact le_trans hbasics.2.2.2.2.2.1 (Nat.le_add_right _ _)
  have hnp3 : p % 3 ≠ 0 :=
    prime_not_dvd_small hp (k := 3) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hbasics.2.2.2.2.2.1)
  have hnp5 : p % 5 ≠ 0 :=
    prime_not_dvd_small hp (k := 5) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hbasics.2.2.2.2.2.1)
  have hnq5 : q % 5 ≠ 0 :=
    prime_not_dvd_small hq (k := 5) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hq31)
  have hnq7 : q % 7 ≠ 0 :=
    prime_not_dvd_small hq (k := 7) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hq31)
  have hfin : ∀ d₀ t₀ s₀ k c : ℕ, d = d₀ → t₀ * 2 = d₀ → t₀ < s₀ → s₀ ≤ s → k + c ≤ p →
      (1 + k) * d₀ * (h - 2) + (t₀ - 1 + p) + k * (s₀ - t₀ - 1 + p) + c * (s₀ - 1 + p) < p * s₀ →
      (1 + k) * d * (h - 2) + (t - 1 + p) + k * (s - t - 1 + p) + c * (s - 1 + p) < p * s := by
    intro d₀ t₀ s₀ k c ed et h1 h2 h3 h0
    have et' : t = t₀ := by clear * - hbasics ed et; omega
    rw [ed, et']; exact c1a_of_s_ge h1 h2 h3 h0
  have hdh2 : 2 * (d * (h - 2)) = d * p - 3 * d := by
    rw [Nat.mul_left_comm, hbasics.2.2.2.2.1, Nat.mul_sub, Nat.mul_comm d 3]
  have hdple : 3 * d ≤ d * p := by
    rw [Nat.mul_comm 3 d]; exact Nat.mul_le_mul_left d (show 3 ≤ p by omega)
  have hc1b_kc2 : d < s - t → s ≤ 2 * d → 4 * s + 8 * p < d * p + 3 * d + 8 →
      max 2 KC * d * (h - 2) + (t - 1 + p) + (d - 1 + p) + p * (s - t - d) +
        KC * (s - 1 + p) < p * s := by
    intro hlt hle2 hineq
    have hkc2 : KC = 2 :=
      hKC_eq 1 (by clear * - hlt hbasics; omega) (by clear * - hle2 hbasics; omega)
    have hsplit : p * (s - t - d) + p * (t + d) = p * s := by
      rw [← Nat.mul_add, show s - t - d + (t + d) = s by clear * - hlt; omega]
    have hptd : 2 * (p * (t + d)) = 3 * (d * p) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 2 p t, hbasics.2.2.1, Nat.mul_comm p d]
      omega
    rw [hkc2, show max 2 2 = 2 from rfl, Nat.mul_assoc 2 d (h - 2)]
    clear * - hsplit hptd hdh2 hdple hineq hbasics; omega
  have hs_hi : 3 * s ≤ p + d - 2 := by clear * - hs_eq hbasics; omega
  by_cases h1 : s - t ≤ d
  · left
    have hk2 : K₂ = 1 := hK2_eq 0 (by clear * - hbasics; omega) (by clear * - h1 hbasics; omega)
    have hkc : KC ≤ 2 := by
      by_cases hc : s ≤ d
      · rw [hKC_eq 0 (by clear * - hbasics; omega) (by clear * - hc hbasics; omega)]; omega
      · rw [hKC_eq 1 (by clear * - hc; omega) (by clear * - h1 hbasics; omega)]
    have hkc_mul : KC * (s - 1 + p) ≤ 2 * (s - 1 + p) := Nat.mul_le_mul_right _ hkc
    have hd5s : d + 5 ≤ s := by clear * - h2d hs_eq hodd_p hodd_s hbasics; omega
    have hps : d * p + 5 * p ≤ p * s := by
      have hm := Nat.mul_le_mul_left p hd5s
      rwa [Nat.mul_add, Nat.mul_comm p d, Nat.mul_comm p 5] at hm
    rw [hk2, show 1 + 1 = 2 from rfl, one_mul, Nat.mul_assoc 2 d (h - 2)]
    clear * - hkc_mul hps hdh2 hdple hs_hi hbasics; omega
  · by_cases h2 : s - t ≤ 2 * d
    · have hk2 : K₂ = 2 :=
        hK2_eq 1 (by clear * - h1; omega) (by clear * - h2 hbasics; omega)
      by_cases hkc2 : s ≤ 2 * d
      · right; refine ⟨Nat.lt_of_not_ge h1, hc1b_kc2 (Nat.lt_of_not_ge h1) hkc2 ?_⟩
        by_cases hd10 : 10 ≤ d
        · have h10p : 10 * p ≤ d * p := Nat.mul_le_mul_right p hd10
          clear * - h10p hs_hi hbasics; omega
        · exfalso
          have hd8' : d = 8 := by clear * - hd10 hbasics; omega
          have hp31 : p ≤ 43 := by clear * - hd8' hkc2 hs_eq hbasics; omega
          have hp3' : p % 3 = 2 := by
            rw [hbasics.2.1, hd8', Nat.add_mod] at hq3; clear * - hnp3 hq3; omega
          have hp2 : p = 35 ∨ p = 41 := by
            have h31 := hbasics.2.2.2.2.2.1; clear * - h31 hp31 hodd_p hp3'; omega
          rcases hp2 with rfl | rfl
          · exact hnp5 rfl
          · exact hnq7 (by rw [hbasics.2.1, hd8'])
      · left
        have hkc3 : KC = 3 :=
          hKC_eq 2 (by clear * - hkc2; omega) (by clear * - h2 hbasics; omega)
        rw [hk2, hkc3]
        by_cases hd14 : 14 ≤ d
        · have hps : 2 * (d * p) + p ≤ p * s := by
            have hm := Nat.mul_le_mul_left p (show 2 * d + 1 ≤ s by omega)
            rwa [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 2,
              Nat.mul_assoc, Nat.mul_comm p d] at hm
          have h14p : 14 * p ≤ d * p := Nat.mul_le_mul_right p hd14
          rw [show (1 + 2) * d * (h - 2) = 3 * (d * (h - 2)) by rw [Nat.mul_assoc]]
          clear * - hps h14p hdh2 hdple hs_hi hbasics; omega
        · have hd_c : d = 12 ∨ d = 10 ∨ d = 8 := by clear * - hd14 hbasics; omega
          rcases hd_c with hd' | hd' | hd'
          · have hs0 : 25 ≤ s := by clear * - hd' hkc2 hodd_s; omega
            exact hfin 12 6 25 2 3 hd' rfl (by omega) hs0
              (by clear * - hbasics; omega) (by clear * - hd' hs0 hs_hi hbasics; omega)
          · have hne : p ≠ 55 ∧ p ≠ 57 :=
              ⟨fun e => hnp5 (e ▸ rfl), fun e => hnp3 (e ▸ rfl)⟩
            have hs0 : 23 ≤ s := by clear * - hd' hkc2 hodd_s hs_eq hbasics hne; omega
            exact hfin 10 5 23 2 3 hd' rfl (by omega) hs0
              (by clear * - hbasics; omega) (by clear * - hd' hs0 hs_hi hbasics; omega)
          · have hne : p ≠ 45 ∧ p ≠ 47 :=
              ⟨fun e => hnp3 (e ▸ rfl),
               fun e => hnq5 (by clear * - e hd' hbasics; omega)⟩
            have hs0 : 19 ≤ s := by clear * - hd' hkc2 hodd_s hs_eq hbasics hne; omega
            exact hfin 8 4 19 2 3 hd' rfl (by omega) hs0
              (by clear * - hbasics; omega) (by clear * - hd' hs0 hs_hi hbasics; omega)
    · by_cases h3 : s - t ≤ 3 * d
      · left
        exact verify_cert_c1_k2_three hodd_p hodd_s hbasics hs_eq hs_hi h2 h3
          (hK2_eq 2 (by clear * - h2 hbasics; omega) (by clear * - h3 hbasics; omega))
          hKC_eq hdh2 hdple hnp3 hnp5 hnq5 hnot59 hnot71 hnot73
      · left
        by_cases hsm : (d = 8 ∧ p ≤ 184) ∨ (d = 10 ∧ p ≤ 146) ∨ (d = 12 ∧ p ≤ 136)
        · exact cert_c1_k2_ge_four_fin hp hq hodd_p hodd_s hbasics.2.1 hq3 hbasics.2.2.1
            hbasics.2.2.2.1 (by rwa [hbasics.2.1] at hs_eq) (Nat.lt_of_not_ge h3)
            hK2_def hKC_def hsm
        · have hdK2 : d * K₂ ≤ s - t - 1 + d := by
            rw [hK2_def, Nat.mul_add, Nat.mul_one]
            exact Nat.add_le_add_right (Nat.mul_div_le (s - t - 1) d) d
          have hdKC : d * KC ≤ s - 1 + d := by
            rw [hKC_def, Nat.mul_add, Nat.mul_one]
            exact Nat.add_le_add_right (Nat.mul_div_le (s - 1) d) d
          exact cert_c1_k2_ge_four hp5 hbasics.1 hbasics.2.2.1 hbasics.2.2.2.2.1
            (by clear * - h3 hs_hi hbasics; omega) hs_hi (by clear * - hs_eq hbasics; omega)
            (Nat.lt_of_not_ge h3) hsm hdK2 hdKC

/-- Arithmetic verification of Certificate C2 for the 9 boundary lines
`2 * (q - p) - p ∈ {-13, -11, -7, +5, +7, +11, +13, +17, +19}` when `(p + 1) / 2 ≥ s` and `(p, q)`
is not among the 16 small pairs. -/
private lemma apLb_ge_of_mul {p d₂ L g c : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d₂)
    (hgp : g ≤ p) (hcg : c * d₂ ≤ g)
    (hmul : p + c * d₂ ≤ d₂ * (L - 1) + g + 1) :
    c ≤ apLb p d₂ L g := by
  by_cases hc0 : c = 0
  · subst hc0; exact Nat.zero_le _
  · have hdg : d₂ ≤ g := (Nat.le_mul_of_pos_left d₂ (by omega)).trans hcg
    have hne1 : ¬ (L = 0 ∨ d₂ = 0 ∨ g < d₂ ∨ p < g) := by omega
    have hne2 : ¬ (d₂ * (L - 1) + g + 1 ≤ p) := by
      have : 1 ≤ c * d₂ := hd.trans (Nat.le_mul_of_pos_left d₂ (by omega)); omega
    rw [apLb, if_neg hne1, if_neg hne2]
    exact (Nat.le_div_iff_mul_le hd).2 (le_min hcg (by omega))

private lemma apLb_pair_ge {p d₂ a g c1 c2 : ℕ} (hd : 1 ≤ d₂) (h12 : c2 ≤ c1 ∧ c1 ≤ c2 + 1)
    (hc1g : c1 * d₂ ≤ g) (hag : a + g = p) (ha2 : 2 ≤ a) :
    let L := 2 * ((a - 2) / d₂) + c1 + c2 + 4
    c1 + c2 ≤ apLb p d₂ ((L + 1) / 2) g + apLb p d₂ (L / 2) g := by
  dsimp only
  set Q := (a - 2) / d₂
  have hq : a - 1 ≤ d₂ * (Q + 1) := by
    have h1 : d₂ * Q + (a - 2) % d₂ = a - 2 := Nat.div_add_mod (a - 2) d₂
    have h2 := Nat.mod_lt (a - 2) hd
    rw [Nat.mul_add, Nat.mul_one]
    generalize d₂ * Q = dQ at h1 ⊢; omega
  set L := 2 * Q + c1 + c2 + 4
  have hb1 : c1 ≤ apLb p d₂ ((L + 1) / 2) g := by
    refine apLb_ge_of_mul (by omega) hd (by omega) hc1g ?_
    have hm := Nat.mul_le_mul_left d₂ (show Q + 1 + c1 ≤ (L + 1) / 2 - 1 by omega)
    rw [Nat.mul_add, Nat.mul_comm d₂ c1] at hm; omega
  have hb2 : c2 ≤ apLb p d₂ (L / 2) g := by
    refine apLb_ge_of_mul (by omega) hd (by omega)
      ((Nat.mul_le_mul_right d₂ h12.1).trans hc1g) ?_
    have hm := Nat.mul_le_mul_left d₂ (show Q + 1 + c2 ≤ L / 2 - 1 by omega)
    rw [Nat.mul_add, Nat.mul_comm d₂ c2] at hm; omega
  omega

private lemma apUb_le_two_wrap {p d₂ L w : ℕ} (hp : 0 < p) (_hd : 1 ≤ d₂) (hL : 1 ≤ L)
    (hw : 1 ≤ w) (h2p : d₂ * (L - 1) + (w - 1) < 2 * p) :
    apUb p d₂ L w ≤ (w - 1) / d₂ + 1 +
      if d₂ * (L - 1) + (w - 1) < p then 0
      else (d₂ * (L - 1) + (w - 1) - p) / d₂ + 1 := by
  have hne : ¬ (L = 0 ∨ w = 0) := by omega
  simp only [apUb, hne, ↓reduceIte]
  set S := d₂ * (L - 1) + (w - 1)
  refine (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ?_)
  split_ifs with hlt
  · rw [Nat.div_eq_of_lt hlt, zero_mul, zero_add, add_zero]; exact Nat.min_le_left _ _
  · have hdiv1 : S / p = 1 := by
      rw [show S = (S - p) + 1 * p by omega, Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt (by omega), zero_add]
    have hmod1 : S % p = S - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hdiv1, one_mul, hmod1]
    exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans (by omega)

private lemma boundary_c2_apply {p q s d₂ : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q)
    (hq2p : q < 2 * p) (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    (hd₂1 : 1 ≤ d₂) (hd₂_eq : 2 * (q - p) = p - d₂ ∨ 2 * (q - p) = p + d₂)
    (hLc_def : ∀ need g Lc₁ La₃ S₁ S₂ : ℕ,
      need = (p + 1) / 2 - s + 1 → g = (p - s) / 2 →
      Lc₁ = 2 * ((s - 2) / d₂) + need + 4 →
      La₃ = 2 * ((p - g - 2) / d₂) + (need + 3) / 4 + (need + 1) / 4 + 4 →
      S₁ = d₂ * (La₃ / 2 - 1) + ((q - p) / 2 - 1) →
      S₂ = d₂ * (La₃ / 2 - 1) + (s - (q - p) / 2 - 1) →
      d₂ < p ∧ 2 ≤ s ∧ 1 ≤ (q - p) / 2 ∧ 1 ≤ s - (q - p) / 2 ∧
        ((need + 1) / 2) * d₂ ≤ p - s ∧ ((need + 3) / 4) * d₂ ≤ g ∧
        Lc₁ < (p + 1) / 2 ∧ La₃ ≤ (p + 1) / 2 ∧
        (Lc₁ + La₃ ≤ (p + 1) / 2 + 1 ∨
          (S₁ < p ∧ S₂ < p ∧
            2 * (((q - p) / 2 - 1) / d₂ + 1) + 2 * ((s - (q - p) / 2 - 1) / d₂ + 1) +
              (Lc₁ - 1) < s) ∨
          (p ≤ S₁ ∧ S₁ < 2 * p ∧ S₂ < p ∧
            2 * (((q - p) / 2 - 1) / d₂ + 1 + ((S₁ - p) / d₂ + 1)) +
              2 * ((s - (q - p) / 2 - 1) / d₂ + 1) + (Lc₁ - 1) < s) ∨
          (p ≤ S₁ ∧ S₁ < 2 * p ∧ p ≤ S₂ ∧ S₂ < 2 * p ∧
            2 * (((q - p) / 2 - 1) / d₂ + 1 + ((S₁ - p) / d₂ + 1)) +
              2 * ((s - (q - p) / 2 - 1) / d₂ + 1 + ((S₂ - p) / d₂ + 1)) +
              (Lc₁ - 1) < s))) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  set need := (p + 1) / 2 - s + 1
  set g := (p - s) / 2
  set Lc₁ := 2 * ((s - 2) / d₂) + need + 4
  set La₃ := 2 * ((p - g - 2) / d₂) + (need + 3) / 4 + (need + 1) / 4 + 4
  set S₁ := d₂ * (La₃ / 2 - 1) + ((q - p) / 2 - 1)
  set S₂ := d₂ * (La₃ / 2 - 1) + (s - (q - p) / 2 - 1)
  rcases hLc_def need g Lc₁ La₃ S₁ S₂ rfl rfl rfl rfl rfl rfl with
    ⟨hd₂p, hs2, ht1, hst1, hc1C, hc1A, hLc_hi, hLa_hi, hmid0⟩
  clear hLc_def
  have hLc_pos : 1 ≤ Lc₁ := Nat.le_add_left 1 _
  have hLa_pos : 1 ≤ La₃ := Nat.le_add_left 1 _
  have hLa_half : 1 ≤ La₃ / 2 := by
    have h4 : 4 ≤ La₃ := Nat.le_add_left 4 _; clear_value La₃; clear * - h4; omega
  have hLc_eq : 2 * ((s - 2) / d₂) + (need + 1) / 2 + need / 2 + 4 = Lc₁ := by
    change 2 * ((s - 2) / d₂) + (need + 1) / 2 + need / 2 + 4 = 2 * ((s - 2) / d₂) + need + 4
    generalize (s - 2) / d₂ = u; clear_value need; clear * -; omega
  have hg_b : p - g + g = p ∧ 2 ≤ p - g := by
    have hsp : s < p := by clear * - hp5 hq2p hs_hi; omega
    change p - (p - s) / 2 + (p - s) / 2 = p ∧ 2 ≤ p - (p - s) / 2
    clear * - hp5 hsp; omega
  have hn1 : 1 ≤ need := Nat.le_add_left 1 _
  have hs_pos : 3 ≤ s := by clear * - hs2 hodd_s; omega
  have hsp' : s ≤ p := by clear * - hq2p hs_hi; omega
  have hLa_eq : 2 * ((p - g - 2) / d₂) + (need + 3) / 4 + (need + 1) / 4 + 4 = La₃ := rfl
  have hg_eq : g = (p - s) / 2 := rfl
  have hS1_eq : S₁ = d₂ * (La₃ / 2 - 1) + ((q - p) / 2 - 1) := rfl
  have hS2_eq : S₂ = d₂ * (La₃ / 2 - 1) + (s - (q - p) / 2 - 1) := rfl
  clear_value Lc₁ La₃ S₁ S₂ g
  have hmC := apLb_pair_ge (p := p) (d₂ := d₂) (a := s) (g := p - s)
    (c1 := (need + 1) / 2) (c2 := need / 2) hd₂1
    (by clear_value need; clear * - hn1; omega) hc1C
    (by clear * - hsp'; omega) hs2
  have hmA := apLb_pair_ge (p := p) (d₂ := d₂) (a := p - g) (g := g)
    (c1 := (need + 3) / 4) (c2 := (need + 1) / 4) hd₂1
    (by clear_value need; clear * - hn1; omega) hc1A hg_b.1 hg_b.2
  dsimp only at hmC hmA
  rw [hLc_eq] at hmC; rw [hLa_eq, hg_eq] at hmA
  refine generic_upper_of_cert_c2 (Lc₁ := Lc₁) (La₃ := La₃) hp hp5 hpq hq2p hodd_q hodd_s
    hs_pos hs_lo hs_hi hd₂1 hd₂p hd₂_eq ⟨hLc_pos, hLc_hi⟩ ⟨hLa_pos, hLa_hi⟩
    ((show need ≤ (need + 1) / 2 + need / 2 by clear_value need; clear * -; omega).trans hmC)
    (by
      have h2n : need ≤ 2 * ((need + 3) / 4 + (need + 1) / 4) := by
        clear_value need; clear * -; omega
      exact h2n.trans (Nat.mul_le_mul_left 2 hmA)) ?_
  clear hmC hmA
  rcases hmid0 with h2z | h3
  · exact Or.inl h2z
  · right
    have hS12 : S₁ < 2 * p ∧ S₂ < 2 * p := by
      rcases h3 with ⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, _, h2, _⟩
      · exact ⟨by clear * - h1; omega, by clear * - h2; omega⟩
      · exact ⟨h1, by clear * - h2; omega⟩
      · exact ⟨h1, h2⟩
    have u1 := apUb_le_two_wrap hp.pos hd₂1 hLa_half ht1 (hS1_eq ▸ hS12.1)
    have u2 := apUb_le_two_wrap hp.pos hd₂1 hLa_half hst1 (hS2_eq ▸ hS12.2)
    rw [← hS1_eq] at u1; rw [← hS2_eq] at u2
    have hle_half : (La₃ - 1) / 2 ≤ La₃ / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    have u1' := (apUb_mono_L hp.pos hd₂1 hle_half).trans u1
    have u2' := (apUb_mono_L hp.pos hd₂1 hle_half).trans u2
    have htot : apUb p d₂ (La₃ / 2) ((q - p) / 2) + apUb p d₂ (La₃ / 2) (s - (q - p) / 2) +
        apUb p d₂ ((La₃ - 1) / 2) ((q - p) / 2) +
        apUb p d₂ ((La₃ - 1) / 2) (s - (q - p) / 2) ≤
        2 * (((q - p) / 2 - 1) / d₂ + 1 + if S₁ < p then 0 else (S₁ - p) / d₂ + 1) +
        2 * ((s - (q - p) / 2 - 1) / d₂ + 1 + if S₂ < p then 0 else (S₂ - p) / d₂ + 1) := by
      have ha := (Nat.add_le_add u1 u1').trans (le_of_eq (Nat.two_mul _).symm)
      have hb := (Nat.add_le_add u2 u2').trans (le_of_eq (Nat.two_mul _).symm)
      have hsum := Nat.add_le_add ha hb
      exact (le_of_eq (by ac_rfl)).trans hsum
    refine Nat.lt_of_le_of_lt (Nat.add_le_add_right htot _) ?_
    rcases h3 with ⟨h1, h2, hlt⟩ | ⟨h1a, _, h2, hlt⟩ | ⟨h1a, _, h2a, _, hlt⟩
    · rwa [if_pos h1, if_pos h2, add_zero, add_zero]
    · rwa [if_neg (Nat.not_lt.2 h1a), if_pos h2, add_zero]
    · rwa [if_neg (Nat.not_lt.2 h1a), if_neg (Nat.not_lt.2 h2a)]

/-- Arithmetic verification of Certificate C2 across all 9 boundary lines
`2 * (q - p) - p ∈ {-13, -11, -7, 5, 7, 11, 13, 17, 19}`. -/
private lemma boundary_c2_neg {p q s d₂ m pr sr need gr : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hq2p : q < 2 * p)
    (hodd_q : q % 2 = 1) (hodd_s : s % 2 = 1)
    (hs_lo : (q - p) / 2 ≤ s) (hs_hi : 3 * s ≤ q - 2)
    (hd₂1 : 1 ≤ d₂) (hd₂_eq : 2 * (q - p) = p - d₂)
    (hm : p = 4 * m + pr ∧ s = 2 * m - sr)
    (hcheck : ∀ Lc₁ La₃ : ℕ,
      2 * q = 12 * m + 3 * pr - d₂ →
      Lc₁ = 2 * ((2 * m - sr - 2) / d₂) + (need + 4) →
      La₃ = 2 * ((4 * m + pr - (m + gr) - 2) / d₂) + ((need + 3) / 4 + (need + 1) / 4 + 4) →
      need = (4 * m + pr + 1) / 2 - (2 * m - sr) + 1 ∧
      m + gr = (4 * m + pr - (2 * m - sr)) / 2 ∧
      d₂ < 4 * m + pr ∧ 2 ≤ 2 * m - sr ∧ 1 ≤ (q - p) / 2 ∧ 1 ≤ 2 * m - sr - (q - p) / 2 ∧
      ((need + 1) / 2) * d₂ ≤ 4 * m + pr - (2 * m - sr) ∧ ((need + 3) / 4) * d₂ ≤ m + gr ∧
      Lc₁ < (4 * m + pr + 1) / 2 ∧ La₃ ≤ (4 * m + pr + 1) / 2 ∧
      Lc₁ + La₃ ≤ (4 * m + pr + 1) / 2 + 1) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have h2q : 2 * q = 12 * m + 3 * pr - d₂ := by omega
  refine boundary_c2_apply (d₂ := d₂) hp hp5 hpq hq2p hodd_q hodd_s hs_lo hs_hi hd₂1
    (Or.inl hd₂_eq) (fun need' g' Lc₁ La₃ _ _ hn hg hLc hLa _ _ => ?_)
  have hc0 := hcheck (2 * ((2 * m - sr - 2) / d₂) + (need + 4))
    (2 * ((4 * m + pr - (m + gr) - 2) / d₂) + ((need + 3) / 4 + (need + 1) / 4 + 4)) h2q rfl rfl
  have hn' : need' = need := by rw [hn, hm.1, hm.2, ← hc0.1]
  have hg' : g' = m + gr := by rw [hg, hm.1, hm.2, ← hc0.2.1]
  have hLc' : Lc₁ = 2 * ((2 * m - sr - 2) / d₂) + (need + 4) := by
    rw [hLc, hm.2, hn', Nat.add_assoc]
  have hLa' : La₃ = 2 * ((4 * m + pr - (m + gr) - 2) / d₂) +
      ((need + 3) / 4 + (need + 1) / 4 + 4) := by
    rw [hLa, hm.1, hg', hn']; simp only [Nat.add_assoc]
  rcases hcheck Lc₁ La₃ h2q hLc' hLa' with ⟨_, _, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rw [← hm.1] at a1 a5 a7 a8 a9; rw [← hm.2] at a2 a4 a5; rw [← hn'] at a5 a6; rw [← hg'] at a6
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, Or.inl a9⟩

private lemma boundary_c2_plus5 {p q s m : ℕ} (h21 : 21 ≤ m)
    (hmqs : p = 4 * m + 3 ∧ q = 6 * m + 7 ∧ s = 2 * m + 1)
    {need g Lc₁ La₃ S₁ S₂ : ℕ}
    (hn : need = (p + 1) / 2 - s + 1) (hg : g = (p - s) / 2)
    (hLc : Lc₁ = 2 * ((s - 2) / 5) + need + 4)
    (hLa : La₃ = 2 * ((p - g - 2) / 5) + (need + 3) / 4 + (need + 1) / 4 + 4)
    (hS₁ : S₁ = 5 * (La₃ / 2 - 1) + ((q - p) / 2 - 1))
    (hS₂ : S₂ = 5 * (La₃ / 2 - 1) + (s - (q - p) / 2 - 1)) :
    5 < p ∧ 2 ≤ s ∧ 1 ≤ (q - p) / 2 ∧ 1 ≤ s - (q - p) / 2 ∧
    ((need + 1) / 2) * 5 ≤ p - s ∧ ((need + 3) / 4) * 5 ≤ g ∧
    Lc₁ < (p + 1) / 2 ∧ La₃ ≤ (p + 1) / 2 ∧
    (Lc₁ + La₃ ≤ (p + 1) / 2 + 1 ∨
      (S₁ < p ∧ S₂ < p ∧
        2 * (((q - p) / 2 - 1) / 5 + 1) + 2 * ((s - (q - p) / 2 - 1) / 5 + 1) + (Lc₁ - 1) < s) ∨
      (p ≤ S₁ ∧ S₁ < 2 * p ∧ S₂ < p ∧
        2 * (((q - p) / 2 - 1) / 5 + 1 + ((S₁ - p) / 5 + 1)) +
        2 * ((s - (q - p) / 2 - 1) / 5 + 1) + (Lc₁ - 1) < s) ∨
      (p ≤ S₁ ∧ S₁ < 2 * p ∧ p ≤ S₂ ∧ S₂ < 2 * p ∧
        2 * (((q - p) / 2 - 1) / 5 + 1 + ((S₁ - p) / 5 + 1)) +
        2 * ((s - (q - p) / 2 - 1) / 5 + 1 + ((S₂ - p) / 5 + 1)) + (Lc₁ - 1) < s)) := by
  have hph : (p + 1) / 2 = 2 * m + 2 := by clear * - hmqs; omega
  have hqp : (q - p) / 2 = m + 2 := by clear * - hmqs; omega
  have hng : need = 2 ∧ g = m + 1 := by rw [hn, hg, hph, hmqs.1, hmqs.2.2]; clear * - h21; omega
  have hLc' : Lc₁ = 2 * ((2 * m - 1) / 5) + 6 := by
    rw [hLc, hng.1, hmqs.2.2, show 2 * m + 1 - 2 = 2 * m - 1 by clear * -; omega]
  have hLa' : La₃ = 2 * ((3 * m) / 5) + 5 := by
    rw [hLa, hng.1, hng.2, hmqs.1, show 4 * m + 3 - (m + 1) - 2 = 3 * m by clear * -; omega]
  have hLa2 : La₃ / 2 - 1 = (3 * m) / 5 + 1 := by
    rw [hLa']; generalize (3 * m) / 5 = u; clear * -; omega
  have hS₁' : S₁ = 5 * ((3 * m) / 5) + m + 6 := by
    rw [hS₁, hLa2, hqp]; generalize (3 * m) / 5 = u; clear * -; omega
  have hS₂' : S₂ = 5 * ((3 * m) / 5) + m + 3 := by
    rw [hS₂, hLa2, hqp, hmqs.2.2]; generalize (3 * m) / 5 = u; clear * - h21; omega
  rw [hph, hqp, hng.1, hng.2, hmqs.1, hmqs.2.2, hLc', hLa', hS₁', hS₂']
  clear hn hg hLc hLa hS₁ hS₂ hmqs hph hqp hng hLc' hLa' hLa2 hS₁' hS₂'
  refine ⟨by clear * - h21; omega, by clear * - h21; omega, by clear * -; omega,
    by clear * - h21; omega, by clear * - h21; omega, by clear * - h21; omega,
    by have d1 := Nat.mul_div_le (2 * m - 1) 5
       generalize (2 * m - 1) / 5 = u at d1 ⊢; clear * - h21 d1; omega,
    by have d2 := Nat.mul_div_le (3 * m) 5
       generalize (3 * m) / 5 = u at d2 ⊢; clear * - h21 d2; omega, Or.inr ?_⟩
  set k := m / 5
  set r5 := m % 5
  have hdr5 : m = 5 * k + r5 ∧ r5 < 5 := ⟨(Nat.div_add_mod m 5).symm, Nat.mod_lt m (leRfl rfl)⟩
  clear_value k r5
  have hmk : (m = 5 * k ∧ 5 ≤ k) ∨ (m = 5 * k + 1 ∧ 4 ≤ k) ∨ (m = 5 * k + 2 ∧ 4 ≤ k) ∨
      (m = 5 * k + 3 ∧ 4 ≤ k) ∨ (m = 5 * k + 4 ∧ 4 ≤ k) := by clear * - h21 hdr5; omega
  clear h21 hdr5
  have hdv : ∀ a b r : ℕ, r < 5 → a = 5 * b + r → a / 5 = b := fun a b r hr e => by
    rw [e, Nat.mul_add_div (leRfl rfl), Nat.div_eq_of_lt hr, add_zero]
  rcases hmk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have e1 := hdv (3 * (5 * k)) (3 * k) 0 (leRfl rfl)
      (by clear * - hk; omega)
    have e2 := hdv (2 * (5 * k) - 1) (2 * k - 1) 4 (leRfl rfl)
      (by clear * - hk; omega)
    have e3 := hdv (5 * k + 2 - 1) k 1 (leRfl rfl)
      (by clear * - hk; omega)
    have e4 := hdv (2 * (5 * k) + 1 - (5 * k + 2) - 1) (k - 1) 3 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e1, e2, e3, e4]; clear e1 e2 e3 e4
    have e5 := hdv (5 * (3 * k) + 5 * k + 6 - (4 * (5 * k) + 3)) 0 3 (leRfl rfl)
      (by clear * - hk; omega)
    have e6 := hdv (5 * (3 * k) + 5 * k + 3 - (4 * (5 * k) + 3)) 0 0 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e5, e6]; clear * - hk
    exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩)
  · have e1 := hdv (3 * (5 * k + 1)) (3 * k) 3 (leRfl rfl)
      (by clear * - hk; omega)
    have e2 := hdv (2 * (5 * k + 1) - 1) (2 * k) 1 (leRfl rfl)
      (by clear * - hk; omega)
    have e3 := hdv (5 * k + 1 + 2 - 1) k 2 (leRfl rfl)
      (by clear * - hk; omega)
    have e4 := hdv (2 * (5 * k + 1) + 1 - (5 * k + 1 + 2) - 1) (k - 1) 4 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e1, e2, e3, e4]; clear e1 e2 e3 e4
    have e5 := hdv (5 * (3 * k) + (5 * k + 1) + 6 - (4 * (5 * k + 1) + 3)) 0 0 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e5]; clear * - hk; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · have e1 := hdv (3 * (5 * k + 2)) (3 * k + 1) 1 (leRfl rfl)
      (by clear * - hk; omega)
    have e2 := hdv (2 * (5 * k + 2) - 1) (2 * k) 3 (leRfl rfl)
      (by clear * - hk; omega)
    have e3 := hdv (5 * k + 2 + 2 - 1) k 3 (leRfl rfl)
      (by clear * - hk; omega)
    have e4 := hdv (2 * (5 * k + 2) + 1 - (5 * k + 2 + 2) - 1) k 0 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e1, e2, e3, e4]; clear e1 e2 e3 e4
    have e5 := hdv (5 * (3 * k + 1) + (5 * k + 2) + 6 - (4 * (5 * k + 2) + 3)) 0 2 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e5]; clear * - hk; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · have e1 := hdv (3 * (5 * k + 3)) (3 * k + 1) 4 (leRfl rfl)
      (by clear * - hk; omega)
    have e2 := hdv (2 * (5 * k + 3) - 1) (2 * k + 1) 0 (leRfl rfl)
      (by clear * - hk; omega)
    have e3 := hdv (5 * k + 3 + 2 - 1) k 4 (leRfl rfl)
      (by clear * - hk; omega)
    have e4 := hdv (2 * (5 * k + 3) + 1 - (5 * k + 3 + 2) - 1) k 1 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e1, e2, e3, e4]; clear * - hk; exact Or.inl ⟨by omega, by omega, by omega⟩
  · have e1 := hdv (3 * (5 * k + 4)) (3 * k + 2) 2 (leRfl rfl)
      (by clear * - hk; omega)
    have e2 := hdv (2 * (5 * k + 4) - 1) (2 * k + 1) 2 (leRfl rfl)
      (by clear * - hk; omega)
    have e3 := hdv (5 * k + 4 + 2 - 1) (k + 1) 0 (leRfl rfl)
      (by clear * - hk; omega)
    have e4 := hdv (2 * (5 * k + 4) + 1 - (5 * k + 4 + 2) - 1) k 2 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e1, e2, e3, e4]; clear e1 e2 e3 e4
    have e5 := hdv (5 * (3 * k + 2) + (5 * k + 4) + 6 - (4 * (5 * k + 4) + 3)) 0 1 (leRfl rfl)
      (by clear * - hk; omega)
    rw [e5]; clear * - hk; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)

private lemma generic_upper_boundary_lines {p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hq2p : q < 2 * p) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hs_def : 3 * s = q - 2 ∨ 3 * s = q - 4) (hodd_s : s % 2 = 1)
    (hs_le_h : s ≤ (p + 1) / 2)
    (hnot_f0 : ¬ (p % 4 = 1 ∧ ((q - p) / 2) % 2 = 1 ∧ 3 * ((q - p) / 2) ≤ q - 2))
    (hnot_sm : ¬ isSmallGenericPair p q)
    (hline : (2 * (q - p) = p - 13 ∨ 2 * (q - p) = p - 11 ∨ 2 * (q - p) = p - 7 ∨
        2 * (q - p) = p + 5 ∨ 2 * (q - p) = p + 7 ∨ 2 * (q - p) = p + 11 ∨
        2 * (q - p) = p + 13 ∨ 2 * (q - p) = p + 17 ∨ 2 * (q - p) = p + 19) ∧
      p + 8 ≤ q) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hnp : ∀ p₀ k : ℕ, 2 ≤ k → k < p₀ → p₀ % k = 0 → p ≠ p₀ :=
    fun p₀ k hk hlt h0 ep => prime_not_dvd_small hp (k := k) hk (ep ▸ hlt) (ep ▸ h0)
  have hnq : ∀ q₀ k : ℕ, 2 ≤ k → k < q₀ → q₀ % k = 0 → q ≠ q₀ :=
    fun q₀ k hk hlt h0 eq => prime_not_dvd_small hq (k := k) hk (eq ▸ hlt) (eq ▸ h0)
  have hp11 : 11 ≤ p := by
    have h8 := hline.2
    have h9ne := hnp 9 3 (leRfl rfl) (leRfl rfl) rfl
    clear * - h8 hq2p hodd_p h9ne; omega
  have hp3 : p % 3 ≠ 0 :=
    prime_not_dvd_small hp (k := 3) (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hp11)
  have hsm_hit : ∀ p₀ q₀ : ℕ, p = p₀ → q = q₀ → isSmallGenericPair p₀ q₀ → False :=
    fun _ _ ep eq hm => hnot_sm (ep ▸ eq ▸ hm)
  have hsm_sub : ∀ p₀ q₀ d₂ : ℕ, 2 * (q - p) = p - d₂ → p = p₀ → 2 * (q₀ - p₀) = p₀ - d₂ →
      isSmallGenericPair p₀ q₀ → False := fun _ _ _ hl ep he hm =>
    hsm_hit _ _ ep (by clear * - hpq hl ep he; omega) hm
  have hsm_add : ∀ p₀ q₀ d₂ : ℕ, 2 * (q - p) = p + d₂ → p = p₀ → 2 * (q₀ - p₀) = p₀ + d₂ →
      isSmallGenericPair p₀ q₀ → False := fun _ _ _ hl ep he hm =>
    hsm_hit _ _ ep (by clear * - hpq hl ep he; omega) hm
  clear hq
  have hs_b : 3 * s + 2 ≤ q ∧ q ≤ 3 * s + 4 := by clear * - hs_def hp5 hpq; omega
  clear hs_def
  have hs3p : ∀ p₀ a b c : ℕ, p₀ ≤ p → p ≤ c → p % 4 = p₀ % 4 → p % 3 ≠ 0 →
      a = p₀ + 4 → b = p₀ + 8 → c = p₀ + 12 →
      p = p₀ ∨ p = a ∨ p = b ∨ p = c := fun _ _ _ _ hlo hhi h4 h3 ea eb ec => by
    subst ea eb ec; clear * - hlo hhi h4 h3; omega
  have h11c : ∀ d₂ m pr sr need gr u1 u2 : ℕ,
      p = 4 * m + pr → s = 2 * m - sr → 2 * q = 12 * m + 3 * pr - d₂ →
      d₂ * u1 ≤ 2 * m - sr - 2 → d₂ * u2 ≤ 4 * m + pr - (m + gr) - 2 →
      (need = (4 * m + pr + 1) / 2 - (2 * m - sr) + 1 ∧
        m + gr = (4 * m + pr - (2 * m - sr)) / 2) →
      (d₂ < 4 * m + pr ∧ 2 ≤ 2 * m - sr ∧ 1 ≤ (q - p) / 2 ∧ 1 ≤ 2 * m - sr - (q - p) / 2) →
      (((need + 1) / 2) * d₂ ≤ 4 * m + pr - (2 * m - sr) ∧ ((need + 3) / 4) * d₂ ≤ m + gr) →
      2 * u1 + (need + 4) < (4 * m + pr + 1) / 2 →
      2 * u2 + ((need + 3) / 4 + (need + 1) / 4 + 4) ≤ (4 * m + pr + 1) / 2 →
      2 * u1 + (need + 4) + (2 * u2 + ((need + 3) / 4 + (need + 1) / 4 + 4)) ≤
        (4 * m + pr + 1) / 2 + 1 →
      need = (4 * m + pr + 1) / 2 - (2 * m - sr) + 1 ∧
      m + gr = (4 * m + pr - (2 * m - sr)) / 2 ∧
      d₂ < 4 * m + pr ∧ 2 ≤ 2 * m - sr ∧ 1 ≤ (q - p) / 2 ∧ 1 ≤ 2 * m - sr - (q - p) / 2 ∧
      ((need + 1) / 2) * d₂ ≤ 4 * m + pr - (2 * m - sr) ∧ ((need + 3) / 4) * d₂ ≤ m + gr ∧
      2 * u1 + (need + 4) < (4 * m + pr + 1) / 2 ∧
      2 * u2 + ((need + 3) / 4 + (need + 1) / 4 + 4) ≤ (4 * m + pr + 1) / 2 ∧
      2 * u1 + (need + 4) + (2 * u2 + ((need + 3) / 4 + (need + 1) / 4 + 4)) ≤
        (4 * m + pr + 1) / 2 + 1 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨a, b⟩ ⟨c, d, e, f⟩ ⟨g, h⟩ i j k =>
      ⟨a, b, c, d, e, f, g, h, i, j, k⟩
  rcases hline with ⟨h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9, hd8⟩
  · have hp4 : p % 4 = 1 ∧ 29 ≤ p := by clear * - h1 hd8 hodd_p hodd_q; omega
    have hp95 : 95 ≤ p := by
      by_contra hlt
      by_cases c1 : p ≤ 41
      · rcases hs3p 29 33 37 41 hp4.2 c1 hp4.1 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
        · exact hsm_sub 29 37 13 h1 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hp3 rfl
        · exact hnq 49 7 (leRfl rfl) (leRfl rfl) rfl (by clear * - h1 hpq; omega)
        · exact hnq 55 5 (leRfl rfl) (leRfl rfl) rfl (by clear * - h1 hpq; omega)
      · by_cases c2 : p ≤ 61
        · rcases hs3p 49 53 57 61 (by clear * - c1 hp4 hp3; omega) c2 hp4.1 hp3 rfl rfl rfl with
            rfl | rfl | rfl | rfl
          · exact hnp 49 7 (leRfl rfl) (leRfl rfl) rfl rfl
          · exact hsm_sub 53 73 13 h1 rfl rfl
              (by simp only [isSmallGenericPair, and_self, true_or, or_true])
          · exact hp3 rfl
          · exact hnq 85 5 (leRfl rfl) (leRfl rfl) rfl (by clear * - h1 hpq; omega)
        · by_cases c3 : p ≤ 77
          · rcases hs3p 65 69 73 77 (by clear * - c2 hp4; omega) c3 hp4.1 hp3 rfl rfl rfl with
              rfl | rfl | rfl | rfl
            · exact hnp 65 5 (leRfl rfl) (leRfl rfl) rfl rfl
            · exact hp3 rfl
            · exact hnot_f0 (by clear * - h1 hpq; omega)
            · exact hnp 77 7 (leRfl rfl) (leRfl rfl) rfl rfl
          · rcases (show p = 85 ∨ p = 89 by clear * - c3 hlt hp4 hp3; omega) with rfl | rfl
            · exact hnp 85 5 (leRfl rfl) (leRfl rfl) rfl rfl
            · exact hnot_f0 (by clear * - h1 hpq; omega)
    clear hnp hnq hnot_f0 hnot_sm hsm_hit hs3p
    have hms : p = 4 * (p / 4) + 1 ∧ s = 2 * (p / 4) - 3 := by
      clear * - h1 hp95 hp4 hodd_q hodd_s hs_b; omega
    exact boundary_c2_neg (d₂ := 13) (m := p / 4) (pr := 1) (sr := 3) (need := 5) (gr := 2)
      hp hp5 hpq hq2p hodd_q hodd_s (by clear * - hp95 hms h1 hpq; omega)
      (by clear * - hs_b; omega) (leRfl rfl) h1 hms
      (fun _ _ e1 e2 e3 => by
        have d1 := Nat.mul_div_le (2 * (p / 4) - 3 - 2) 13
        have d2 := Nat.mul_div_le (4 * (p / 4) + 1 - (p / 4 + 2) - 2) 13
        rw [e2, e3]
        generalize (2 * (p / 4) - 3 - 2) / 13 = u1 at d1 ⊢
        generalize (4 * (p / 4) + 1 - (p / 4 + 2) - 2) / 13 = u2 at d2 ⊢
        generalize p / 4 = m at hms e1 d1 d2 ⊢
        have hm0 : 24 ≤ m := by clear * - hp95 hms; omega
        exact h11c 13 m 1 3 5 2 u1 u2 hms.1 hms.2 e1 d1 d2
          (by clear * - hm0; omega) (by clear * - hm0 hms e1; omega) (by clear * - hm0; omega)
          (by clear * - hm0 d1; omega) (by clear * - hm0 d2; omega)
          (by clear * - hm0 d1 d2; omega))
  · have hp37 : 37 ≤ p := by
      by_contra hlt
      rcases (show p = 31 ∨ p = 35 by clear * - h2 hd8 hlt hodd_p hodd_q hp3; omega) with
        rfl | rfl
      · exact hsm_sub 31 41 11 h2 rfl rfl
          (by simp only [isSmallGenericPair, and_self, true_or, or_true])
      · exact hnp 35 5 (leRfl rfl) (leRfl rfl) rfl rfl
    clear hnp hnq hnot_f0 hnot_sm hsm_hit hs3p
    have hms : p = 4 * (p / 4) + 3 ∧ s = 2 * (p / 4) - 1 := by
      clear * - h2 hp37 hodd_p hodd_q hodd_s hs_b; omega
    exact boundary_c2_neg (d₂ := 11) (m := p / 4) (pr := 3) (sr := 1) (need := 4) (gr := 2)
      hp hp5 hpq hq2p hodd_q hodd_s (by clear * - hp37 hms h2 hpq; omega)
      (by clear * - hs_b; omega) (leRfl rfl) h2 hms
      (fun _ _ e1 e2 e3 => by
        have d1 := Nat.mul_div_le (2 * (p / 4) - 1 - 2) 11
        have d2 := Nat.mul_div_le (4 * (p / 4) + 3 - (p / 4 + 2) - 2) 11
        rw [e2, e3]
        generalize (2 * (p / 4) - 1 - 2) / 11 = u1 at d1 ⊢
        generalize (4 * (p / 4) + 3 - (p / 4 + 2) - 2) / 11 = u2 at d2 ⊢
        generalize p / 4 = m at hms e1 d1 d2 ⊢
        have hm0 : 9 ≤ m := by clear * - hp37 hms; omega
        exact h11c 11 m 3 1 4 2 u1 u2 hms.1 hms.2 e1 d1 d2
          (by clear * - hm0; omega) (by clear * - hm0 hms e1; omega) (by clear * - hm0; omega)
          (by clear * - hm0 d1; omega) (by clear * - hm0 d2; omega)
          (by clear * - hm0 d1 d2; omega))
  · have hp4 : p % 4 = 3 ∧ 23 ≤ p := by clear * - h3 hd8 hodd_p hodd_q; omega
    have hp57 : 57 ≤ p := by
      by_contra hlt
      by_cases c1 : p ≤ 35
      · rcases hs3p 23 27 31 35 hp4.2 c1 hp4.1 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
        · exact hsm_sub 23 31 7 h3 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hp3 rfl
        · exact hsm_sub 31 43 7 h3 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hnp 35 5 (leRfl rfl) (leRfl rfl) rfl rfl
      · rcases hs3p 43 47 51 55 (by clear * - c1 hp4 hp3; omega) (by clear * - hlt hp4; omega)
            hp4.1 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
        · exact hsm_sub 43 61 7 h3 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hsm_sub 47 67 7 h3 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hp3 rfl
        · exact hnp 55 5 (leRfl rfl) (leRfl rfl) rfl rfl
    clear hnp hnq hnot_f0 hnot_sm hsm_hit hs3p
    have hms : p = 4 * (p / 4) + 3 ∧ s = 2 * (p / 4) - 1 := by
      clear * - h3 hp57 hp4 hodd_q hodd_s hs_b; omega
    exact boundary_c2_neg (d₂ := 7) (m := p / 4) (pr := 3) (sr := 1) (need := 4) (gr := 2)
      hp hp5 hpq hq2p hodd_q hodd_s (by clear * - hp57 hms h3 hpq; omega)
      (by clear * - hs_b; omega) (leRfl rfl) h3 hms
      (fun _ _ e1 e2 e3 => by
        rw [e2, e3]
        generalize p / 4 = m at hms e1 ⊢
        by_cases h16 : 16 ≤ m
        · have d1 := Nat.mul_div_le (2 * m - 1 - 2) 7
          have d2 := Nat.mul_div_le (4 * m + 3 - (m + 2) - 2) 7
          generalize (2 * m - 1 - 2) / 7 = u1 at d1 ⊢
          generalize (4 * m + 3 - (m + 2) - 2) / 7 = u2 at d2 ⊢
          exact h11c 7 m 3 1 4 2 u1 u2 hms.1 hms.2 e1 d1 d2
            (by clear * - h16; omega) (by clear * - h16 hms e1; omega) (by clear * - h16; omega)
            (by clear * - h16 d1; omega) (by clear * - h16 d2; omega)
            (by clear * - h16 d1 d2; omega)
        · have hm : m = 14 ∨ m = 15 := by clear * - hp57 hms h16; omega
          clear * - hm hms e1
          rcases hm with rfl | rfl <;> omega)
  · clear h11c
    have hp4 : p % 4 = 3 := by clear * - h4 hp11 hodd_p hodd_q; omega
    have hp85 : 85 ≤ p := by
      by_contra hlt
      by_cases c1 : p ≤ 23
      · rcases hs3p 11 15 19 23 hp11 c1 hp4 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
        · exact hsm_add 11 19 5 h4 rfl rfl (by simp only [isSmallGenericPair, and_self, true_or])
        · exact hp3 rfl
        · exact hsm_add 19 31 5 h4 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hsm_add 23 37 5 h4 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
      · by_cases c2 : p ≤ 43
        · rcases hs3p 31 35 39 43 (by clear * - c1 hp4 hp3; omega) c2 hp4 hp3 rfl rfl rfl with
            rfl | rfl | rfl | rfl
          · exact hnq 49 7 (leRfl rfl) (leRfl rfl) rfl (by clear * - h4 hpq; omega)
          · exact hnp 35 5 (leRfl rfl) (leRfl rfl) rfl rfl
          · exact hp3 rfl
          · exact hsm_add 43 67 5 h4 rfl rfl
              (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · by_cases c3 : p ≤ 59
          · rcases hs3p 47 51 55 59 (by clear * - c2 hp4; omega) c3 hp4 hp3 rfl rfl rfl with
              rfl | rfl | rfl | rfl
            · exact hsm_add 47 73 5 h4 rfl rfl
                (by simp only [isSmallGenericPair, and_self, true_or, or_true])
            · exact hp3 rfl
            · exact hnp 55 5 (leRfl rfl) (leRfl rfl) rfl rfl
            · exact hnq 91 7 (leRfl rfl) (leRfl rfl) rfl (by clear * - h4 hpq; omega)
          · rcases hs3p 67 71 75 79 (by clear * - c3 hp4 hp3; omega)
                (by by_cases e : p = 83
                    · exact False.elim (hsm_add 83 127 5 h4 e rfl
                        (by simp only [isSmallGenericPair, and_self, or_true]))
                    · clear * - hlt e hp4; omega)
                hp4 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
            · exact hsm_add 67 103 5 h4 rfl rfl
                (by simp only [isSmallGenericPair, and_self, true_or, or_true])
            · exact hsm_add 71 109 5 h4 rfl rfl
                (by simp only [isSmallGenericPair, and_self, true_or, or_true])
            · exact hp3 rfl
            · exact hnq 121 11 (leRfl rfl) (leRfl rfl) rfl (by clear * - h4 hpq; omega)
    clear hnp hnq hnot_f0 hnot_sm hsm_hit hs3p
    have hmqs : p = 4 * (p / 4) + 3 ∧ q = 6 * (p / 4) + 7 ∧ s = 2 * (p / 4) + 1 := by
      clear * - h4 hp85 hpq hp4 hodd_q hodd_s hs_b; omega
    exact boundary_c2_apply (d₂ := 5) hp hp5 hpq hq2p hodd_q hodd_s
      (by clear * - hp85 hmqs; omega) (by clear * - hp85 hmqs; omega)
      (leRfl rfl) (Or.inr h4) (fun _ _ _ _ _ _ hn hg hLc hLa hS₁ hS₂ =>
        boundary_c2_plus5 (m := p / 4) (by clear * - hp85; omega) hmqs hn hg hLc hLa hS₁ hS₂)
  · clear h11c
    have hp4 : p % 4 = 1 := by clear * - h5 hp11 hodd_p hodd_q; omega
    have hp35 : 35 ≤ p := by
      by_contra hlt
      by_cases e : p = 29
      · subst e; exact hnot_f0 (by clear * - h5 hpq; omega)
      · rcases hs3p 13 17 21 25 (by clear * - hp11 hp4; omega)
            (by clear * - hlt e hp4 hp3; omega) hp4 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
        · exact hnot_f0 (by clear * - h5 hpq; omega)
        · exact hsm_add 17 29 7 h5 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hp3 rfl
        · exact hnp 25 5 (leRfl rfl) (leRfl rfl) rfl rfl
    clear hnp hnq hnot_f0 hnot_sm hsm_hit hs3p
    have hms : p = 4 * (p / 4) + 1 ∧ s = 2 * (p / 4) + 1 := by
      clear * - h5 hp35 hpq hp4 hodd_q hodd_s hs_b; omega
    refine boundary_c2_apply (d₂ := 7) hp hp5 hpq hq2p hodd_q hodd_s
      (by clear * - hp35 hms h5 hpq; omega) (by clear * - hs_b; omega)
      (leRfl rfl) (Or.inr h5) (fun need g Lc₁ La₃ _ _ hn hg hLc hLa _ _ => ?_)
    generalize p / 4 = m at hms
    have h9 : 9 ≤ m ∧ q = 6 * m + 5 := by clear * - hp35 hms h5 hpq; omega
    have hng : need = 1 ∧ g = m := by clear * - hn hg hms h9; omega
    rw [hLc, hLa, hng.1, hng.2, hms.1, hms.2, h9.2]
    have d1 := Nat.mul_div_le (2 * m + 1 - 2) 7
    have d2 := Nat.mul_div_le (4 * m + 1 - m - 2) 7
    have hsum : 2 * ((2 * m + 1 - 2) / 7) + 1 + 4 +
        (2 * ((4 * m + 1 - m - 2) / 7) + (1 + 3) / 4 + (1 + 1) / 4 + 4) ≤
        (4 * m + 1 + 1) / 2 + 1 := by
      by_cases h10 : 10 ≤ m
      · generalize (2 * m + 1 - 2) / 7 = u1 at d1 ⊢
        generalize (4 * m + 1 - m - 2) / 7 = u2 at d2 ⊢
        clear * - h10 d1 d2; omega
      · have hm9 : m = 9 := by clear * - h9 h10; omega
        rw [hm9]
    generalize (2 * m + 1 - 2) / 7 = u1 at d1 hsum ⊢
    generalize (4 * m + 1 - m - 2) / 7 = u2 at d2 hsum ⊢
    clear * - h9 d1 d2 hsum
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, Or.inl hsum⟩
  · clear h11c
    have hp4 : p % 4 = 1 := by clear * - h6 hp11 hodd_p hodd_q; omega
    have hp43 : 43 ≤ p := by
      by_contra hlt
      by_cases c1 : p ≤ 25
      · rcases hs3p 13 17 21 25 (by clear * - hp11 hp4; omega) c1 hp4 hp3 rfl rfl rfl with
          rfl | rfl | rfl | rfl
        · exact hnq 25 5 (leRfl rfl) (leRfl rfl) rfl (by clear * - h6 hpq; omega)
        · exact hnot_f0 (by clear * - h6 hpq; omega)
        · exact hp3 rfl
        · exact hnp 25 5 (leRfl rfl) (leRfl rfl) rfl rfl
      · rcases hs3p 29 33 37 41 (by clear * - c1 hp4; omega) (by clear * - hlt hp4; omega)
            hp4 hp3 rfl rfl rfl with rfl | rfl | rfl | rfl
        · exact hnq 49 7 (leRfl rfl) (leRfl rfl) rfl (by clear * - h6 hpq; omega)
        · exact hp3 rfl
        · exact hsm_add 37 61 11 h6 rfl rfl
            (by simp only [isSmallGenericPair, and_self, true_or, or_true])
        · exact hnot_f0 (by clear * - h6 hpq; omega)
    clear hnp hnq hnot_f0 hnot_sm hsm_hit hs3p
    have hms : p = 4 * (p / 4) + 1 ∧ s = 2 * (p / 4) + 1 := by
      clear * - h6 hp43 hpq hp4 hodd_q hodd_s hs_b; omega
    refine boundary_c2_apply (d₂ := 11) hp hp5 hpq hq2p hodd_q hodd_s
      (by clear * - hp43 hms h6 hpq; omega) (by clear * - hs_b; omega)
      (leRfl rfl) (Or.inr h6) (fun need g Lc₁ La₃ _ _ hn hg hLc hLa _ _ => ?_)
    generalize p / 4 = m at hms
    have h11 : 11 ≤ m ∧ q = 6 * m + 7 := by clear * - hp43 hms h6 hpq; omega
    have hng : need = 1 ∧ g = m := by clear * - hn hg hms h11; omega
    rw [hLc, hLa, hng.1, hng.2, hms.1, hms.2, h11.2]
    have d1 := Nat.mul_div_le (2 * m + 1 - 2) 11
    have d2 := Nat.mul_div_le (4 * m + 1 - m - 2) 11
    generalize (2 * m + 1 - 2) / 11 = u1 at d1 ⊢
    generalize (4 * m + 1 - m - 2) / 11 = u2 at d2 ⊢
    clear * - h11 d1 d2
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, Or.inl (by omega)⟩
  · exfalso; clear * - h7 hs_b hs_le_h hodd_p hodd_q hodd_s hp11; omega
  · exfalso; clear * - h8 hs_b hs_le_h hodd_p hodd_q hodd_s hp11; omega
  · exfalso; clear * - h9 hs_b hs_le_h hodd_p hodd_q hodd_s hp11; omega

private lemma boundary_line_split {p q : ℕ} (hpq : p < q) (hodd_p : p % 2 = 1)
    (hmod3 : (2 * q) % 3 ≠ 0) (hlo : 3 * p ≤ 2 * q + 13) (hhi : 2 * q ≤ 3 * p + 19)
    (hne : 2 * q + 5 ≠ 3 * p ∧ 2 * q + 1 ≠ 3 * p ∧ 2 * q ≠ 3 * p + 1) :
    2 * (q - p) = p - 13 ∨ 2 * (q - p) = p - 11 ∨ 2 * (q - p) = p - 7 ∨
    2 * (q - p) = p + 5 ∨ 2 * (q - p) = p + 7 ∨ 2 * (q - p) = p + 11 ∨
    2 * (q - p) = p + 13 ∨ 2 * (q - p) = p + 17 ∨ 2 * (q - p) = p + 19 := by
  set u := 2 * q + 13 - 3 * p
  have hub : u ≤ 32 ∧ u % 2 = 0 ∧ (u + 2) % 3 ≠ 0 := by
    clear * - hodd_p hmod3 hlo hhi; omega
  have hnu : u ≠ 8 ∧ u ≠ 12 ∧ u ≠ 14 :=
    ⟨fun e => hne.1 (by clear * - e hlo; omega),
     fun e => hne.2.1 (by clear * - e hlo; omega),
     fun e => hne.2.2 (by clear * - e hlo; omega)⟩
  have hsub : ∀ v r : ℕ, u = v → v + r = 13 → 2 * (q - p) = p - r :=
    fun _ _ e hr => by clear * - e hr hpq hlo; omega
  have hadd : ∀ v r : ℕ, u = v → 13 + r = v → 2 * (q - p) = p + r :=
    fun _ _ e hr => by clear * - e hr hpq hlo; omega
  clear_value u
  by_cases c1 : u ≤ 6
  · rcases (show u = 0 ∨ u = 2 ∨ u = 6 by clear * - hub c1; omega) with h | h | h
    · exact Or.inl (hsub 0 13 h rfl)
    · exact Or.inr (Or.inl (hsub 2 11 h rfl))
    · exact Or.inr (Or.inr (Or.inl (hsub 6 7 h rfl)))
  · by_cases c2 : u ≤ 16
    · rcases (show u = 8 ∨ u = 12 ∨ u = 14 by clear * - hub c1 c2; omega) with h | h | h
      · exact False.elim (hnu.1 h)
      · exact False.elim (hnu.2.1 h)
      · exact False.elim (hnu.2.2 h)
    · by_cases c3 : u ≤ 24
      · rcases (show u = 18 ∨ u = 20 ∨ u = 24 by clear * - hub c2 c3; omega) with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hadd 18 5 h rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hadd 20 7 h rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hadd 24 11 h rfl))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
        rcases (show u = 26 ∨ u = 30 ∨ u = 32 by clear * - hub c3; omega) with h | h | h
        · exact Or.inl (hadd 26 13 h rfl)
        · exact Or.inr (Or.inl (hadd 30 17 h rfl))
        · exact Or.inr (Or.inr (hadd 32 19 h rfl))

/-- Complete generic odd-prime upper bound at `N = (3p + 1)q / 2 - 1` for all primes `5 ≤ p < q`
excluding `q = 3p - 2`, `2q = 3p + 1`, and `(p, q) = (7, 13)`. -/
private lemma generic_odd_prime_upper {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q)
    (hnot_exc : ¬ (q = 3 * p - 2 ∨ 2 * q = 3 * p + 1)) (hnot_7_13 : ¬ (p = 7 ∧ q = 13)) :
    ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hodd_p : p % 2 = 1 := prime_odd_of_ge hp (le_trans (leRfl rfl) hp5)
  have hodd_q : q % 2 = 1 :=
    prime_odd_of_ge hq (le_trans (leRfl rfl) (le_trans hp5 (Nat.le_of_lt hpq)))
  have hq3 : q % 3 ≠ 0 :=
    prime_not_dvd_small hq (leRfl rfl) (lt_trans (lt_of_lt_of_le (leRfl rfl) hp5) hpq)
  have hp3 : p % 3 ≠ 0 := prime_not_dvd_small hp (leRfl rfl) (lt_of_lt_of_le (leRfl rfl) hp5)
  by_cases hge3p : 3 * p ≤ q
  · exact large_ratio_upper hp5 hge3p hodd_p hodd_q
      (fun heq => hq3 (by rw [heq, Nat.mul_mod_right]))
  · have hq3p : q < 3 * p := Nat.lt_of_not_ge hge3p
    by_cases hd2 : q = p + 2
    · exact generic_family_f1 hp5 hodd_p hp3 hq3 hd2
    · by_cases hd4 : q = p + 4
      · exact generic_family_f2 (by
          have hp3' : p % 3 = 1 := by rw [hd4, Nat.add_mod] at hq3; clear * - hp3 hq3; omega
          have hne7 : p ≠ 7 := fun e => hnot_exc (Or.inr (by rw [hd4, e]))
          clear * - hp5 hodd_p hp3' hne7; omega) hodd_p hd4
      · by_cases hd6 : q = p + 6
        · exact generic_family_f3 hp5 hodd_p hp3
            (by rintro rfl; exact hnot_7_13 ⟨rfl, hd6⟩)
            (by rintro rfl; exact hnot_exc (Or.inr (by rw [hd6]))) hd6
        · by_cases hf4 : 2 * q = 3 * p - 1
          · exact generic_family_f4
              (by clear * - hp5 hodd_p hodd_q hd2 hd4 hd6 hf4; omega) hodd_p hodd_q hf4
          · by_cases hf5 : 2 * q = 3 * p - 5
            · exact generic_family_f5
                (by clear * - hp5 hpq hodd_p hodd_q hp3 hd4 hd6 hf5; omega) hodd_p hodd_q hf5
            · by_cases hf0 : p % 4 = 1 ∧ ((q - p) / 2) % 2 = 1 ∧ 3 * ((q - p) / 2) ≤ q - 2
              · exact generic_family_f0 hp5 hpq hq3p hf0.1 hodd_q hf0.2.1 hf0.2.2
              · by_cases hsm : isSmallGenericPair p q
                · exact small_generic_pairs_upper hsm
                · have hd8' : p + 8 ≤ q := by clear * - hpq hodd_p hodd_q hd2 hd4 hd6; omega
                  set s := if q % 6 = 5 then (q - 2) / 3 else (q - 4) / 3
                  have hs_p : s % 2 = 1 ∧ (3 * s = q - 2 ∨ 3 * s = q - 4) ∧ 3 * s ≤ q - 2 := by
                    have hq3' : q % 3 = 1 ∨ q % 3 = 2 := by clear * - hq3; omega
                    have hq13 : 13 ≤ q := by clear * - hp5 hd8'; omega
                    dsimp only [s]
                    rcases hq3' with h3 | h3
                    · rw [if_neg (by clear * - hodd_q h3; omega)]; clear * - hodd_q h3 hq13; omega
                    · rw [if_pos (by clear * - hodd_q h3; omega)]; clear * - hodd_q h3 hq13; omega
                  clear_value s
                  have hs_lo : (q - p) / 2 ≤ s := by
                    have hne1 : q ≠ 3 * p - 2 := fun e => hnot_exc (Or.inl e)
                    clear * - hp5 hpq hq3p hne1 hodd_p hodd_q hs_p; omega
                  have hs3 : 3 ≤ s := by clear * - hp5 hd8' hs_p; omega
                  by_cases hC0 : (p + 1) / 2 < s
                  · refine generic_upper_of_ap_sum_lt hp hp5 hpq hq3p hodd_q hs_p.1
                      hs3 hs_lo hs_p.2.2 (fun x₀ _ y₀ _ LA LC _ _ hsum => ?_)
                    dsimp only
                    have h1 : ((Finset.range LA).filter (fun u =>
                        let r := (x₀ + u * (q - p)) % p
                        r < (q - p) / 2 ∨
                          ((p - s) / 2 + (q - p) / 2 ≤ r ∧ r < (p + s) / 2))).card ≤ LA :=
                      (Finset.card_le_card (Finset.filter_subset _ _)).trans
                        (by rw [Finset.card_range])
                    have h2 : ((Finset.range LC).filter (fun v =>
                        (p - (q - s) / 2 % p + p - (y₀ + v * (q - p)) % p) % p < s)).card ≤ LC :=
                      (Finset.card_le_card (Finset.filter_subset _ _)).trans
                        (by rw [Finset.card_range])
                    exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2)
                      (by clear * - hC0 hsum hodd_p; omega)
                  · have hs_le : s ≤ (p + 1) / 2 := Nat.le_of_not_gt hC0
                    have hq2p : q < 2 * p := by
                      have hne5 : p ≠ 5 := by
                        rintro rfl; exact hnot_exc (Or.inl (by clear * - hd8' hs_le hs_p; omega))
                      have hne9 : p ≠ 9 := fun e => hp3 (e ▸ rfl)
                      clear * - hs_le hs_p hp5 hne5 hne9 hodd_p hodd_q; omega
                    by_cases h2d15 : 2 * (q - p) + 15 ≤ p
                    · exact generic_upper_of_cert_c1 hp hp5 hpq hq2p hodd_q hs_p.1
                        (by clear * - hd8' h2d15 hs_p; omega) hs_p.2.2
                        (verify_cert_c1_region hp hq hp5 hodd_p hodd_q hq3
                          hd8' h2d15 hs_p.2.1 hs_p.1
                          (fun ⟨e1, e2⟩ => hsm (e1 ▸ e2 ▸ by
                            simp only [isSmallGenericPair, and_self, true_or, or_true]))
                          (fun ⟨e1, e2⟩ => hsm (e1 ▸ e2 ▸ by
                            simp only [isSmallGenericPair, and_self, true_or, or_true]))
                          (fun ⟨e1, e2⟩ => hf0 (by subst e1 e2; exact ⟨rfl, rfl, leRfl rfl⟩)))
                    · have hhi' : 2 * q ≤ 3 * p + 19 := by
                        clear * - hs_le hs_p hp5 hodd_p hodd_q; omega
                      have hmod3 : (2 * q) % 3 ≠ 0 := by
                        rw [Nat.mul_mod]; clear * - hq3; omega
                      have hline' := boundary_line_split hpq hodd_p hmod3
                        (by clear * - h2d15 hpq hodd_p; omega) hhi'
                        ⟨fun h => hf5 (by clear * - h hpq; omega),
                         fun h => hf4 (by clear * - h hpq; omega),
                         fun h => hnot_exc (Or.inr h)⟩
                      exact generic_upper_boundary_lines hp hq hp5 hpq hq2p hodd_p hodd_q
                        hs_p.2.1 hs_p.1 hs_le hf0 hsm ⟨hline', hd8'⟩

/-! ### Section 6: Lockstep four-chain completion and `+1` lower bound for E1, E2, and `(7, 13)` -/

/-- Walking helper along `gap_interval_step`: if a length-`Δ` zero-interval `[z₀, z₀ + Δ - 1]`
(`Δ = d₂ - d₁ ≥ 1`) is disjoint from `A` and lies in `[max d₂ (d₂ + M + 1 - kmin), kmin - d₂ - 1]`,
then `A` is disjoint from `[M + 1 - d₁ - d₂, d₁ + d₂ - 1]`. -/
private lemma zero_interval_forbids_middle {A : Finset ℕ} {M d₁ d₂ kmin z₀ : ℕ}
    (hbound : ∀ a ∈ A, a ≤ M) (h0 : 0 ∈ A) (hno : ¬ HasUniqueNatOverlapPoint A)
    (hd1 : 1 ≤ d₁) (hd12 : d₁ < d₂) (hfreed2 : ¬ hasNatDiff A d₂)
    (honly : ∀ u : ℕ, 1 ≤ u → u < kmin → ¬ hasNatDiff A u → d₁ ≤ u ∧ u ≤ d₂)
    (hz₀_lo1 : d₂ ≤ z₀) (hz₀_lo2 : d₂ + M + 1 ≤ z₀ + (d₂ - d₁) + kmin)
    (hz₀_hi : z₀ + (d₂ - d₁) ≤ kmin - d₂)
    (hzero : ∀ w : ℕ, z₀ ≤ w → w < z₀ + (d₂ - d₁) → w ∉ A) :
    ∀ z ∈ A, M + 1 ≤ z + d₁ + d₂ → z < d₁ + d₂ → False := by
  have hstep := gap_interval_step hbound h0 hno hd1 (by omega) hfreed2 honly
  set Δ := d₂ - d₁
  have hup : ∀ n z : ℕ, z ≤ z₀ → z₀ ≤ z + n → z ∈ A → M + 1 ≤ z + d₁ + d₂ → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hzle hzn hzA hzlo
      by_cases hzz : z = z₀
      · exact hzero z₀ le_rfl (by omega) (hzz ▸ hzA)
      · rcases hstep.1 z hzA hzlo (by omega) with ⟨z', hz'A, h1, h2⟩
        by_cases hge : z₀ ≤ z'
        · exact hzero z' hge (by omega) hz'A
        · exact ih (z₀ - z') (by omega) z' (by omega) (by omega) hz'A (by omega)
  have hdn : ∀ n z : ℕ, z₀ + Δ ≤ z → z ≤ z₀ + Δ + n → z ∈ A → z < d₁ + d₂ → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hzge hzn hzA hzhi
      rcases hstep.2 z hzA (by omega) (by omega) hzhi with ⟨z', hz'A, h1, h2⟩
      by_cases hlt : z' < z₀ + Δ
      · exact hzero z' (by omega) hlt hz'A
      · exact ih (z - (z₀ + Δ) - 1) (by omega) z' (by omega) (by omega) hz'A (by omega)
  intro z hzA hzlo hzhi
  by_cases h1 : z ≤ z₀
  · exact hup (z₀ - z) z h1 (by omega) hzA hzlo
  · by_cases h2 : z < z₀ + Δ
    · exact hzero z (by omega) h2 hzA
    · exact hdn (z - (z₀ + Δ)) z (by omega) (by omega) hzA hzhi

/-- Lockstep identity between the left and right `4`-chain choices in the `d₁`-free completion `B`
on `[0, (3p + 1)q / 2 - 1]` when `2 * d₁ = p * q + s`, `s` is odd, and `3 * s ≤ q - 2`: writing
`k₄ = (q - 3 * s) / 2`, for every `w < q` we have `w < k₄ ∧ w + d₁ ∈ A` if and only if
`s ≤ w ∧ w - s < k₄ ∧ 2 * d₁ + (w - s) ∈ A`. -/
private lemma four_chain_lockstep {p q d₁ s : ℕ}
    (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hodd_s : s % 2 = 1) (h2d1 : 2 * d₁ = p * q + s) (h3s : 3 * s ≤ q - 2)
    {A : Finset ℕ} (hmodq : ∀ j < q, (A.filter (fun x => x % q = j)).card = p)
    (hAB : A ⊆
      (((Finset.range ((3 * p + 1) * q / 2 - 3 * d₁)).image
          (fun u => if u + d₁ ∈ A then u + d₁ else u)) ∪
        iccNat ((3 * p + 1) * q / 2 - 3 * d₁) (d₁ - 1)) ∪
      (((Finset.range ((3 * p + 1) * q / 2 - 3 * d₁)).image
          (fun v => if 2 * d₁ + v ∈ A then 2 * d₁ + v else 3 * d₁ + v)) ∪
        iccNat (2 * d₁ + ((3 * p + 1) * q / 2 - 3 * d₁)) (3 * d₁ - 1))) :
    let k₄ := (3 * p + 1) * q / 2 - 3 * d₁
    ∀ w < q, (w < k₄ ∧ w + d₁ ∈ A) ↔ (s ≤ w ∧ w - s < k₄ ∧ 2 * d₁ + (w - s) ∈ A) := by
  have h5q : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have h2F : 2 * ((3 * p + 1) * q / 2) = 3 * (p * q) + q := by
    have h1 : (3 * p + 1) * q = 3 * (p * q) + q := by
      rw [← Nat.mul_assoc 3 p q, Nat.add_mul, one_mul]
    have h2 : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    clear * - h1 h2; omega
  dsimp only
  set k₄ := (3 * p + 1) * q / 2 - 3 * d₁
  have h2k4 : 2 * k₄ = q - 3 * s ∧ k₄ + 3 * d₁ = (3 * p + 1) * q / 2 := by
    clear * - h2F h2d1 h3s; omega
  clear_value k₄
  have hpmq : 2 * (((p - 1) / 2) * q) = p * q - q := by
    rw [← Nat.mul_assoc, odd_two_mul_pred_div hodd_p]
    have h1 : (p - 1) * q + q = p * q := by
      rw [show (p - 1) * q + q = (p - 1 + 1) * q by rw [Nat.add_mul, one_mul],
        Nat.sub_add_cancel (le_trans (leRfl rfl) hp5)]
    clear * - h1; omega
  have hd1_q : d₁ = ((p - 1) / 2) * q + (q + s) / 2 := by
    clear * - h2d1 hpmq h5q hodd_q hodd_s; omega
  have h3d1_q : 3 * d₁ = (p + (p - 1) / 2) * q + (q + 3 * s) / 2 := by
    rw [Nat.add_mul]; clear * - h2d1 hpmq h5q hodd_q hodd_s; omega
  let IL := (Finset.range k₄).image (fun u => if u + d₁ ∈ A then u + d₁ else u)
  let CL := iccNat k₄ (d₁ - 1)
  let IR := (Finset.range k₄).image (fun v => if 2 * d₁ + v ∈ A then 2 * d₁ + v else 3 * d₁ + v)
  let CR := iccNat (2 * d₁ + k₄) (3 * d₁ - 1)
  have hB_ge : ∀ r < q, p ≤
      (IL.filter (fun x => x % q = r)).card + (CL.filter (fun x => x % q = r)).card +
      ((IR.filter (fun x => x % q = r)).card + (CR.filter (fun x => x % q = r)).card) := by
    intro r hr
    have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun x => x % q = r) hAB)
    rw [hmodq r hr] at h1
    refine h1.trans ?_
    have h2 := Finset.card_union_le ((IL ∪ CL).filter (fun x => x % q = r))
      ((IR ∪ CR).filter (fun x => x % q = r))
    rw [← Finset.filter_union] at h2
    refine h2.trans (Nat.add_le_add ?_ ?_)
    · rw [Finset.filter_union]; exact Finset.card_union_le _ _
    · rw [Finset.filter_union]; exact Finset.card_union_le _ _
  clear hAB hmodq
  have hm_ud : ∀ u < k₄, (u + d₁) % q = (q + s) / 2 + u := fun u hu => by
    rw [show u + d₁ = ((p - 1) / 2) * q + ((q + s) / 2 + u) by
        rw [hd1_q]; clear * -; omega,
      Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by clear * - hu h2k4 h3s; omega)]
  have hm_2d : ∀ v < k₄, (2 * d₁ + v) % q = s + v := fun v hv => by
    rw [h2d1, Nat.add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by clear * - hv h2k4 h3s; omega)]
  have hm_3d : ∀ v < k₄, (3 * d₁ + v) % q = (q + 3 * s) / 2 + v := fun v hv => by
    rw [show 3 * d₁ + v = (p + (p - 1) / 2) * q + ((q + 3 * s) / 2 + v) by
        rw [h3d1_q]; clear * -; omega,
      Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by clear * - hv h2k4 h3s; omega)]
  have hdk_dm : (d₁ - k₄) / q = (p - 1) / 2 ∧ (d₁ - k₄) % q = 2 * s :=
    div_mod_of_eq (by clear * - h3s hodd_s; omega) (by clear * - h3s hodd_s; omega)
      (show d₁ - k₄ = ((p - 1) / 2) * q + 2 * s by
        clear * - hd1_q h2k4 h3s hodd_q hodd_s; omega)
  have hC_cnt : ∀ a b m₀ r : ℕ, r < q → 1 ≤ d₁ - k₄ → a + (d₁ - k₄) - 1 = b →
      a % q = m₀ → m₀ < q → ¬ ((r + q - m₀) % q < 2 * s) →
      ((iccNat a b).filter (fun x => x % q = r)).card = (p - 1) / 2 := by
    intro a b m₀ r hr hd1k hab ham _ hnot
    have hc := card_filter_mod_icc a (d₁ - k₄) q r hd1k (by clear * - hr; omega) hr
    rwa [hab, hdk_dm.1, hdk_dm.2, ham, if_neg hnot, add_zero] at hc
  have hm_CR : (2 * d₁ + k₄) % q = s + k₄ := by
    rw [h2d1, Nat.add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by clear * - h2k4 h3s hodd_s; omega)]
  have hkm : k₄ % q = k₄ := Nat.mod_eq_of_lt (by clear * - h2k4 h3s hodd_s; omega)
  clear hdk_dm
  have hkb : k₄ < d₁ ∧ 2 * k₄ + 3 * s = q ∧ s + k₄ < q := by
    have h5q' := Nat.mul_le_mul_right q hp5
    clear * - h2k4 hodd_s hodd_q h3s h2d1 h5q'; omega
  have hfwd : ∀ u < k₄, u + d₁ ∈ A → s ≤ u ∧ u - s < k₄ ∧ 2 * d₁ + (u - s) ∈ A := by
    intro u hu huA
    have huq : u < q := by clear * - hu hkb; omega
    have hge := hB_ge u huq
    have hIL0 : (IL.filter (fun x => x % q = u)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxm
      rcases Finset.mem_image.1 hx with ⟨u', hu', rfl⟩
      rw [Finset.mem_range] at hu'
      split_ifs at hxm with h'
      · rw [hm_ud u' hu'] at hxm; clear * - hxm hu hkb; omega
      · rw [Nat.mod_eq_of_lt (by clear * - hu' hkb; omega)] at hxm; subst u'; exact h' huA
    have hCL : (CL.filter (fun x => x % q = u)).card = (p - 1) / 2 :=
      hC_cnt k₄ (d₁ - 1) k₄ u huq (by clear * - hkb; omega) (by clear * - hkb; omega) hkm
        (by clear * - hkb; omega)
        (by rw [Nat.mod_eq_of_lt (show u + q - k₄ < q by clear * - hu huq; omega)]
            clear * - hu hkb; omega)
    have hCR : (CR.filter (fun x => x % q = u)).card = (p - 1) / 2 :=
      hC_cnt (2 * d₁ + k₄) (3 * d₁ - 1) (s + k₄) u huq (by clear * - hkb; omega)
        (by clear * - hkb; omega) hm_CR hkb.2.2
        (by rw [Nat.mod_eq_of_lt (show u + q - (s + k₄) < q by clear * - hu huq; omega)]
            clear * - hu hkb; omega)
    have hIR_pos : 0 < (IR.filter (fun x => x % q = u)).card := by
      clear * - hge hIL0 hCL hCR hp5 hodd_p; omega
    rcases Finset.card_pos.1 hIR_pos with ⟨x, hx⟩
    rcases Finset.mem_filter.1 hx with ⟨hxI, hxm⟩
    rcases Finset.mem_image.1 hxI with ⟨v, hv, rfl⟩
    rw [Finset.mem_range] at hv
    split_ifs at hxm with hvA
    · rw [hm_2d v hv] at hxm
      exact ⟨by clear * - hxm; omega, by clear * - hv hxm; omega,
        by rwa [show u - s = v by clear * - hxm; omega]⟩
    · rw [hm_3d v hv] at hxm; clear * - hu hxm hkb; omega
  have hbwd : ∀ v < k₄, 2 * d₁ + v ∈ A → v + s < k₄ ∧ v + s + d₁ ∈ A := by
    intro v hv hvA
    set r₁ := (q + 3 * s) / 2 + v
    have hr₁_eq : r₁ = k₄ + 3 * s + v := by clear * - hkb; omega
    clear_value r₁
    have hr₁q : r₁ < q := by clear * - hv hkb hr₁_eq; omega
    have hge := hB_ge r₁ hr₁q
    have hIR0 : (IR.filter (fun x => x % q = r₁)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxm
      rcases Finset.mem_image.1 hx with ⟨v', hv', rfl⟩
      rw [Finset.mem_range] at hv'
      split_ifs at hxm with h'
      · rw [hm_2d v' hv'] at hxm; clear * - hxm hv' hkb hr₁_eq hodd_s; omega
      · rw [hm_3d v' hv'] at hxm
        have hvv : v' = v := by clear * - hxm hr₁_eq hkb; omega
        subst v'; exact h' hvA
    have hCL : (CL.filter (fun x => x % q = r₁)).card = (p - 1) / 2 :=
      hC_cnt k₄ (d₁ - 1) k₄ r₁ hr₁q (by clear * - hkb; omega) (by clear * - hkb; omega) hkm
        (by clear * - hkb; omega) (by
          rw [show r₁ + q - k₄ = (r₁ - k₄) + q by clear * - hr₁_eq; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by clear * - hr₁q; omega)]; clear * - hr₁_eq hodd_s; omega)
    have hCR : (CR.filter (fun x => x % q = r₁)).card = (p - 1) / 2 :=
      hC_cnt (2 * d₁ + k₄) (3 * d₁ - 1) (s + k₄) r₁ hr₁q (by clear * - hkb; omega)
        (by clear * - hkb; omega) hm_CR hkb.2.2 (by
          rw [show r₁ + q - (s + k₄) = (r₁ - (s + k₄)) + q by clear * - hr₁_eq; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - hr₁q; omega)]
          clear * - hr₁_eq; omega)
    have hIL_pos : 0 < (IL.filter (fun x => x % q = r₁)).card := by
      clear * - hge hIR0 hCL hCR hp5 hodd_p; omega
    rcases Finset.card_pos.1 hIL_pos with ⟨x, hx⟩
    rcases Finset.mem_filter.1 hx with ⟨hxI, hxm⟩
    rcases Finset.mem_image.1 hxI with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    split_ifs at hxm with huA
    · rw [hm_ud u hu] at hxm
      have huv : u = v + s := by clear * - hxm hr₁_eq hkb; omega
      subst u; exact ⟨hu, huA⟩
    · rw [Nat.mod_eq_of_lt (by clear * - hu hkb; omega)] at hxm
      clear * - hxm hu hr₁_eq hodd_s; omega
  intro w _
  refine ⟨fun ⟨h1, h2⟩ => hfwd w h1 h2, fun ⟨h1, h2, h3⟩ => ?_⟩
  rcases hbwd (w - s) h2 h3 with ⟨ha, hb⟩
  rw [Nat.sub_add_cancel h1] at ha hb
  exact ⟨ha, hb⟩

/-- Lockstep four-chain mod-`pq` completion theorem: suppose `5 ≤ p < q` are odd,
`f = (3p + 1)q / 2 - 1`, `d₁ = (p * q + s) / 2` with `s` odd and `3 * s ≤ q - 2`, and
`A ⊆ [0, f - 2 * d₁] ∪ [2 * d₁, f]` is `d₁`-free and admissible on `[0, f]`. Letting
`B₀ = iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) f` (two disjoint blocks of equal length
`d₁`), every residue `r < p` has `q ≤ (B₀.filter (· % p = r)).card`, and for every `j < q` with
`(B₀.filter (· % q = j)).card = p + 1` there exists `b ∈ B₀` with `b % q = j` and
`q + 1 ≤ (B₀.filter (· % p = b % p)).card`. -/
private lemma four_chain_completion_obstruction {p q d₁ s : ℕ}
    (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hodd_s : s % 2 = 1) (h2d1 : 2 * d₁ = p * q + s) (h3s : 3 * s ≤ q - 2)
    {A : Finset ℕ} (hA : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A)
    (hfree1 : ¬ hasNatDiff A d₁)
    (hmid : ∀ z ∈ A, z ≤ (3 * p + 1) * q / 2 - 1 - 2 * d₁ ∨ 2 * d₁ ≤ z) :
    let B₀ := iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) ((3 * p + 1) * q / 2 - 1)
    (∀ r < p, q ≤ (B₀.filter (fun x => x % p = r)).card) ∧
    (∀ j < q, (B₀.filter (fun x => x % q = j)).card = p + 1 →
      ∃ b ∈ B₀, b % q = j ∧ q + 1 ≤ (B₀.filter (fun x => x % p = b % p)).card) := by
  dsimp only
  have h5q : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  set f := (3 * p + 1) * q / 2 - 1
  have h2F : 2 * (f + 1) = 3 * (p * q) + q := by
    have h1 : (3 * p + 1) * q = 3 * (p * q) + q := by
      rw [← Nat.mul_assoc 3 p q, Nat.add_mul, one_mul]
    have h2 : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    omega
  set k₄ := f + 1 - 3 * d₁
  have h2k4 : 2 * k₄ = q - 3 * s ∧ k₄ + 3 * d₁ = f + 1 := (by omega)
  have hr_start : 2 * d₁ + k₄ = p * q + (q - s) / 2 := by omega
  have hk₄_def : k₄ = (3 * p + 1) * q / 2 - 3 * d₁ := by omega
  clear_value f k₄
  rcases hA with ⟨hbound, _, _, hmodp, hmodq⟩
  let BL := ((Finset.range k₄).image (fun u => if u + d₁ ∈ A then u + d₁ else u)) ∪
    iccNat k₄ (d₁ - 1)
  let BR := ((Finset.range k₄).image
      (fun v => if 2 * d₁ + v ∈ A then 2 * d₁ + v else 3 * d₁ + v)) ∪
    iccNat (2 * d₁ + k₄) (3 * d₁ - 1)
  let B := BL ∪ BR
  have hAB : A ⊆ B := by
    intro a ha
    have haf := hbound a ha
    rcases hmid a ha with hlo | hhi
    · apply Finset.mem_union_left
      by_cases hak : a < k₄
      · apply Finset.mem_union_left
        refine Finset.mem_image.2 ⟨a, Finset.mem_range.2 hak, ?_⟩
        have hnot : a + d₁ ∉ A := fun h => hfree1 ⟨a, ha, h⟩
        simp only [hnot, ↓reduceIte]
      · by_cases had : a < d₁
        · exact Finset.mem_union_right _ (mem_iccNat.2 (by clear * - hak had; omega))
        · apply Finset.mem_union_left
          refine Finset.mem_image.2
            ⟨a - d₁, Finset.mem_range.2 (by clear * - hlo had h2k4; omega), ?_⟩
          simp only [Nat.sub_add_cancel (Nat.le_of_not_lt had), ha, ↓reduceIte]
    · apply Finset.mem_union_right
      by_cases h1 : a < 2 * d₁ + k₄
      · apply Finset.mem_union_left
        refine Finset.mem_image.2
          ⟨a - 2 * d₁, Finset.mem_range.2 (by clear * - hhi h1; omega), ?_⟩
        simp only [Nat.add_sub_of_le hhi, ha, ↓reduceIte]
      · by_cases h2 : a < 3 * d₁
        · exact Finset.mem_union_right _ (mem_iccNat.2 (by clear * - h1 h2; omega))
        · apply Finset.mem_union_left
          have h3a : 3 * d₁ + (a - 3 * d₁) = a := Nat.add_sub_of_le (Nat.le_of_not_lt h2)
          refine Finset.mem_image.2
            ⟨a - 3 * d₁, Finset.mem_range.2 (by clear * - haf h2 h2k4; omega), ?_⟩
          have hnot : 2 * d₁ + (a - 3 * d₁) ∉ A := fun h =>
            hfree1 ⟨2 * d₁ + (a - 3 * d₁), h,
              by rwa [show 2 * d₁ + (a - 3 * d₁) + d₁ = a by clear * - h3a; omega]⟩
          simp only [hnot, ↓reduceIte, h3a]
  have hlock := four_chain_lockstep hp5 hodd_p hodd_q hodd_s h2d1 h3s hmodq
    (by dsimp only [B, BL, BR] at hAB; rwa [hk₄_def] at hAB)
  dsimp only at hlock; rw [← hk₄_def] at hlock; clear hk₄_def
  set B₀ := iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) f
  have hB0_card : B₀.card = 2 * d₁ := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun _ h1 h2 =>
      Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 h1).2
        (by clear * - hodd_s h2d1 h3s h5q; omega)) (mem_iccNat.1 h2).1)),
      card_iccNat, card_iccNat]
    clear * - h2d1 h2k4 hr_start h5q; omega
  have hB_card : B.card = 2 * d₁ := by
    have hk4d : k₄ < d₁ := by omega
    have hmodL : ∀ u < k₄, (if u + d₁ ∈ A then u + d₁ else u) % d₁ = u := fun u hu => by
      have hud : u < d₁ := lt_trans hu hk4d
      by_cases c : u + d₁ ∈ A
      · rw [if_pos c, Nat.add_mod_right, Nat.mod_eq_of_lt hud]
      · rw [if_neg c, Nat.mod_eq_of_lt hud]
    have hmodR : ∀ v < k₄, (if 2 * d₁ + v ∈ A then 2 * d₁ + v else 3 * d₁ + v) % d₁ = v :=
      fun v hv => by
        have hvd : v < d₁ := lt_trans hv hk4d
        by_cases c : 2 * d₁ + v ∈ A
        · rw [if_pos c]; exact mod_eq_of_eq_add_mul (Nat.add_comm _ _) hvd
        · rw [if_neg c]; exact mod_eq_of_eq_add_mul (Nat.add_comm _ _) hvd
    have hdBL : Disjoint ((Finset.range k₄).image (fun u => if u + d₁ ∈ A then u + d₁ else u))
        (iccNat k₄ (d₁ - 1)) := Finset.disjoint_left.2 (fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨u, hu, rfl⟩
      have hu' := Finset.mem_range.1 hu; have h2' := mem_iccNat.1 h2
      have eq := hmodL u hu'
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt h2'.2
        (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hk4d) Nat.one_pos))] at eq
      exact Nat.not_lt_of_ge h2'.1 (by rw [eq]; exact hu'))
    have hdBR : Disjoint
        ((Finset.range k₄).image (fun v => if 2 * d₁ + v ∈ A then 2 * d₁ + v else 3 * d₁ + v))
        (iccNat (2 * d₁ + k₄) (3 * d₁ - 1)) := Finset.disjoint_left.2 (fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨v, hv, rfl⟩
      have hv' := Finset.mem_range.1 hv; have h2' := mem_iccNat.1 h2
      by_cases c : 2 * d₁ + v ∈ A
      · rw [if_pos c] at h2'; exact Nat.not_lt_of_ge h2'.1 (Nat.add_lt_add_left hv' _)
      · rw [if_neg c] at h2'; omega)
    have hdLR : Disjoint BL BR := Finset.disjoint_left.2 (fun x h1 h2 => by
      have hx1 : x < d₁ + k₄ := by
        rcases Finset.mem_union.1 h1 with ha | hb
        · rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
          have hu' := Finset.mem_range.1 hu
          by_cases c : u + d₁ ∈ A
          · rw [if_pos c, Nat.add_comm]; exact Nat.add_lt_add_left hu' d₁
          · rw [if_neg c]; exact lt_trans hu' (lt_of_lt_of_le hk4d (Nat.le_add_right d₁ k₄))
        · exact lt_of_le_of_lt (mem_iccNat.1 hb).2 (by omega)
      have hx2 : 2 * d₁ ≤ x := by
        rcases Finset.mem_union.1 h2 with ha | hb
        · rcases Finset.mem_image.1 ha with ⟨v, _, rfl⟩
          split_ifs
          · exact Nat.le_add_right _ _
          · exact le_trans (Nat.mul_le_mul_right d₁ (leRfl rfl)) (Nat.le_add_right _ _)
        · exact le_trans (Nat.le_add_right _ _) (mem_iccNat.1 hb).1
      exact Nat.not_le_of_gt (lt_trans hx1 (by rwa [Nat.two_mul, Nat.add_lt_add_iff_left])) hx2)
    rw [Finset.card_union_of_disjoint hdLR, Finset.card_union_of_disjoint hdBL,
      Finset.card_union_of_disjoint hdBR,
      Finset.card_image_of_injOn (fun u₁ h1 u₂ h2 h => by
        rw [← hmodL u₁ (Finset.mem_range.1 h1), ← hmodL u₂ (Finset.mem_range.1 h2), h]),
      Finset.card_image_of_injOn (fun v₁ h1 v₂ h2 h => by
        rw [← hmodR v₁ (Finset.mem_range.1 h1), ← hmodR v₂ (Finset.mem_range.1 h2), h]),
      Finset.card_range, card_iccNat, card_iccNat]
    clear * - hk4d; omega
  let φ : ℕ → ℕ := fun b =>
    if d₁ ≤ b ∧ b < 2 * d₁ then b + p * q
    else if 2 * d₁ ≤ b ∧ b < 2 * d₁ + k₄ then b - p * q
    else b
  have hB_cases : ∀ b ∈ B,
      (b < k₄ ∧ b + d₁ ∉ A) ∨ (k₄ ≤ b ∧ b < d₁) ∨ (d₁ ≤ b ∧ b < d₁ + k₄ ∧ b - d₁ + d₁ ∈ A) ∨
      (2 * d₁ ≤ b ∧ b < 2 * d₁ + k₄ ∧ 2 * d₁ + (b - 2 * d₁) ∈ A) ∨
      (2 * d₁ + k₄ ≤ b ∧ b < 3 * d₁) ∨
      (3 * d₁ ≤ b ∧ b < 3 * d₁ + k₄ ∧ 2 * d₁ + (b - 3 * d₁) ∉ A) := by
    intro b hb
    rcases Finset.mem_union.1 hb with hL | hR
    · rcases Finset.mem_union.1 hL with ha | hc
      · rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
        rw [Finset.mem_range] at hu
        split_ifs with huA
        · exact Or.inr (Or.inr (Or.inl
            ⟨Nat.le_add_left _ _, by rwa [Nat.add_comm, Nat.add_lt_add_iff_left],
             by rwa [Nat.add_sub_cancel]⟩))
        · exact Or.inl ⟨hu, huA⟩
      · have hc' := mem_iccNat.1 hc
        exact Or.inr (Or.inl ⟨hc'.1, by clear * - hc' h2d1 hodd_s; omega⟩)
    · rcases Finset.mem_union.1 hR with ha | hc
      · rcases Finset.mem_image.1 ha with ⟨v, hv, rfl⟩
        rw [Finset.mem_range] at hv
        split_ifs with hvA
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hv _,
             by rwa [Nat.add_sub_cancel_left]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hv _,
             by rwa [Nat.add_sub_cancel_left]⟩))))
      · have hc' := mem_iccNat.1 hc
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hc'.1, by clear * - hc' h2d1 hodd_s; omega⟩))))
  have hφ_val : ∀ b ∈ B,
      (φ b = b ∧ ((b < k₄ ∧ b + d₁ ∉ A) ∨ (k₄ ≤ b ∧ b < d₁) ∨
        (2 * d₁ + k₄ ≤ b ∧ b < 3 * d₁) ∨
        (3 * d₁ ≤ b ∧ b < 3 * d₁ + k₄ ∧ 2 * d₁ + (b - 3 * d₁) ∉ A))) ∨
      (φ b = b + p * q ∧ d₁ + s ≤ b ∧ b < d₁ + k₄ ∧ 2 * d₁ + (b - d₁ - s) ∈ A) ∨
      (φ b = b - p * q ∧ 2 * d₁ ≤ b ∧ b < 2 * d₁ + k₄ - s ∧ (b - p * q) + d₁ ∈ A) := by
    intro b hb
    have hkd : k₄ < d₁ ∧ k₄ + s ≤ q := by clear * - h2k4 h2d1 h3s h5q; omega
    rcases hB_cases b hb with c1 | c2 | c3 | c4 | c5 | c6
    · left; refine ⟨?_, Or.inl c1⟩; dsimp only [φ]
      rw [if_neg (by clear * - c1 hkd; omega), if_neg (by clear * - c1 hkd; omega)]
    · left; refine ⟨?_, Or.inr (Or.inl c2)⟩; dsimp only [φ]
      rw [if_neg (by clear * - c2; omega), if_neg (by clear * - c2; omega)]
    · have hl := (hlock (b - d₁) (by clear * - c3 hkd; omega)).1 ⟨by clear * - c3; omega, c3.2.2⟩
      right; left; refine ⟨?_, by have h := hl.1; clear * - c3 h; omega, c3.2.1, hl.2.2⟩
      dsimp only [φ]; rw [if_pos (by clear * - c3 hkd; omega)]
    · have hl := (hlock (b - 2 * d₁ + s) (by clear * - c4 hkd; omega)).2
        ⟨Nat.le_add_left _ _, by clear * - c4; omega, by rw [Nat.add_sub_cancel]; exact c4.2.2⟩
      right; right
      refine ⟨?_, c4.1, by have h := hl.1; clear * - c4 h; omega,
        by rw [show b - p * q = b - 2 * d₁ + s by clear * - c4 h2d1; omega]; exact hl.2⟩
      dsimp only [φ]; rw [if_neg (by clear * - c4; omega), if_pos ⟨c4.1, c4.2.1⟩]
    · left; refine ⟨?_, Or.inr (Or.inr (Or.inl c5))⟩; dsimp only [φ]
      rw [if_neg (by clear * - c5; omega), if_neg (by clear * - c5; omega)]
    · left; refine ⟨?_, Or.inr (Or.inr (Or.inr c6))⟩; dsimp only [φ]
      rw [if_neg (by clear * - c6 hkd; omega), if_neg (by clear * - c6 hkd; omega)]
  have hφ_mem : ∀ b ∈ B, φ b ∈ B₀ := by
    intro b hb
    have hm0 : ∀ y : ℕ, y < d₁ ∨ (2 * d₁ + k₄ ≤ y ∧ y ≤ f) → y ∈ B₀ := fun y hy =>
      hy.elim
        (fun h => Finset.mem_union_left _ (mem_iccNat.2 ⟨Nat.zero_le _, by clear * - h; omega⟩))
        (fun h => Finset.mem_union_right _ (mem_iccNat.2 ⟨hr_start ▸ h.1, h.2⟩))
    have hlin0 : k₄ < d₁ ∧ k₄ + 3 * d₁ = f + 1 ∧ 2 * d₁ = p * q + s :=
      ⟨by clear * - h2k4 h2d1 h5q; omega, h2k4.2, h2d1⟩
    rcases hφ_val b hb with ⟨he, c1 | c2 | c3 | c4⟩ | ⟨he, h1, h2, _⟩ | ⟨he, h1, h2, _⟩
    · rw [he]; exact hm0 _ (Or.inl (lt_trans c1.1 hlin0.1))
    · rw [he]; exact hm0 _ (Or.inl c2.2)
    · rw [he]; exact hm0 _ (Or.inr ⟨c3.1, by clear * - c3 hlin0; omega⟩)
    · rw [he]; exact hm0 _ (Or.inr ⟨by clear * - c4 hlin0; omega, by clear * - c4 hlin0; omega⟩)
    · rw [he]; exact hm0 _ (Or.inr ⟨by clear * - h1 h2 hlin0; omega, by clear * - h2 hlin0; omega⟩)
    · rw [he]; exact hm0 _ (Or.inl (by clear * - h1 h2 hlin0; omega))
  have hφ_mod : ∀ b ∈ B, φ b % (p * q) = b % (p * q) := by
    intro b hb
    rcases hφ_val b hb with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, h1, _, _⟩
    · rw [he]
    · rw [he, Nat.add_mod_right]
    · rw [he]; conv_rhs => rw [show b = (b - p * q) + p * q by omega, Nat.add_mod_right]
  have hφ_modp : ∀ b ∈ B, φ b % p = b % p := fun b hb => by
    have := congrArg (fun x => x % p) (hφ_mod b hb)
    simpa only [Nat.mod_mul_right_mod] using this
  have hφ_modq : ∀ b ∈ B, φ b % q = b % q := fun b hb => by
    have := congrArg (fun x => x % q) (hφ_mod b hb)
    rw [Nat.mul_comm p q] at this
    simpa only [Nat.mod_mul_right_mod] using this
  have hφ_inj : Set.InjOn φ (B : Set ℕ) := by
    have hk4d : k₄ < d₁ := by clear * - h2k4 h2d1 h5q; omega
    have hdle : d₁ ≤ 2 * d₁ + k₄ := by clear * -; omega
    have htag : ∀ b ∈ B, (φ b < d₁ ∧ ((φ b = b ∧ (b < k₄ → φ b + d₁ ∉ A)) ∨
        (φ b = b - p * q ∧ p * q ≤ b ∧ φ b < k₄ ∧ φ b + d₁ ∈ A))) ∨
        (2 * d₁ + k₄ ≤ φ b ∧ ((φ b = b ∧ (3 * d₁ ≤ b → 2 * d₁ + (φ b - 3 * d₁) ∉ A)) ∨
        (φ b = b + p * q ∧ 3 * d₁ ≤ φ b ∧ 2 * d₁ + (φ b - 3 * d₁) ∈ A))) := fun b hb => by
      rcases hφ_val b hb with ⟨he, c1 | c2 | c3 | c4⟩ | ⟨he, h1, h2, hA'⟩ | ⟨he, h1, h2, hA'⟩
      · exact Or.inl ⟨by rw [he]; exact lt_trans c1.1 hk4d,
          Or.inl ⟨he, fun _ => by rw [he]; exact c1.2⟩⟩
      · exact Or.inl ⟨by rw [he]; exact c2.2,
          Or.inl ⟨he, fun h => absurd h (Nat.not_lt_of_ge c2.1)⟩⟩
      · exact Or.inr ⟨by rw [he]; exact c3.1,
          Or.inl ⟨he, fun h => absurd h (Nat.not_le_of_gt c3.2)⟩⟩
      · exact Or.inr ⟨by clear * - he c4 hk4d; omega,
          Or.inl ⟨he, fun _ => by rw [he]; exact c4.2.2⟩⟩
      · have h3 : 3 * d₁ ≤ φ b := by clear * - he h1 h2d1; omega
        exact Or.inr ⟨by clear * - he h1 h2 h2d1 hk4d; omega, Or.inr ⟨he, h3,
          by rwa [show φ b - 3 * d₁ = b - d₁ - s by clear * - he h1 h2d1; omega]⟩⟩
      · exact Or.inl ⟨by clear * - he h1 h2 h2d1 hk4d; omega,
          Or.inr ⟨he, by clear * - h1 h2d1; omega, by clear * - he h1 h2 h2d1; omega, he ▸ hA'⟩⟩
    intro b₁ h1 b₂ h2 heq
    rcases htag b₁ h1 with ⟨l1, t1⟩ | ⟨r1, t1⟩ <;> rcases htag b₂ h2 with ⟨l2, t2⟩ | ⟨r2, t2⟩
    · rcases t1 with ⟨e1, n1⟩ | ⟨e1, p1, k1, y1⟩ <;> rcases t2 with ⟨e2, n2⟩ | ⟨e2, p2, k2, y2⟩
      · exact e1.symm.trans (heq.trans e2)
      · exact absurd (heq ▸ y2) (n1 (e1 ▸ heq.symm ▸ k2))
      · exact absurd (heq.symm ▸ y1) (n2 (e2 ▸ heq ▸ k1))
      · have e12 := e1.symm.trans (heq.trans e2); clear * - e12 p1 p2; omega
    · exact absurd (heq ▸ l1) (Nat.not_lt_of_ge (le_trans hdle r2))
    · exact absurd (heq.symm ▸ l2) (Nat.not_lt_of_ge (le_trans hdle r1))
    · rcases t1 with ⟨e1, n1⟩ | ⟨e1, g1, y1⟩ <;> rcases t2 with ⟨e2, n2⟩ | ⟨e2, g2, y2⟩
      · exact e1.symm.trans (heq.trans e2)
      · exact absurd (heq ▸ y2) (n1 (e1 ▸ heq.symm ▸ g2))
      · exact absurd (heq.symm ▸ y1) (n2 (e2 ▸ heq ▸ g1))
      · exact Nat.add_right_cancel (e1.symm.trans (heq.trans e2))
  have hφ_surj : B.image φ = B₀ := Finset.eq_of_subset_of_card_le
    (fun y hy => by rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩; exact hφ_mem b hb)
    (by rw [Finset.card_image_of_injOn hφ_inj, hB_card, hB0_card])
  have hcnt : ∀ m r : ℕ, (∀ b ∈ B, φ b % m = b % m) →
      (B₀.filter (fun x => x % m = r)).card = (B.filter (fun x => x % m = r)).card := by
    intro m r hfm
    have himg : B₀.filter (fun x => x % m = r) = (B.filter (fun x => x % m = r)).image φ := by
      rw [← hφ_surj]; ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨b, hb, hby⟩, hyr⟩ => ⟨b, ⟨hb, by rw [← hfm b hb, hby, hyr]⟩, hby⟩,
        fun ⟨b, ⟨hb, hbr⟩, hby⟩ => ⟨⟨b, hb, hby⟩, by rw [← hby, hfm b hb, hbr]⟩⟩
    rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
  refine ⟨fun r hr => ?_, fun j hj hcj => ?_⟩
  · rw [hcnt p r hφ_modp, ← hmodp r hr]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hAB)
  · rw [hcnt q j hφ_modq] at hcj
    have hsub : A.filter (fun x => x % q = j) ⊆ B.filter (fun x => x % q = j) :=
      Finset.filter_subset_filter _ hAB
    have hne : ((B.filter (fun x => x % q = j)) \ (A.filter (fun x => x % q = j))).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_sdiff_of_subset hsub, hcj, hmodq j hj]; omega)
    rcases hne with ⟨x, hx⟩
    rcases Finset.mem_sdiff.1 hx with ⟨hxB, hxnotA⟩
    rcases Finset.mem_filter.1 hxB with ⟨hxBm, hxj⟩
    have hxA : x ∉ A := fun h => hxnotA (Finset.mem_filter.2 ⟨h, hxj⟩)
    refine ⟨φ x, hφ_mem x hxBm, (hφ_modq x hxBm).trans hxj, ?_⟩
    rw [hcnt p ((φ x) % p) hφ_modp, hφ_modp x hxBm]
    have hsub_p : insert x (A.filter (fun y => y % p = x % p)) ⊆
        B.filter (fun y => y % p = x % p) := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hyA
      · exact Finset.mem_filter.2 ⟨hxBm, rfl⟩
      · rcases Finset.mem_filter.1 hyA with ⟨h1, h2⟩
        exact Finset.mem_filter.2 ⟨hAB h1, h2⟩
    have hc := Finset.card_le_card hsub_p
    rw [Finset.card_insert_of_notMem (fun h => hxA (Finset.mem_filter.1 h).1),
      hmodp (x % p) (Nat.mod_lt _ (by omega))] at hc
    omega

/-- Top mid-gap elimination at `N = (3p + 1)q / 2 - 1`: if `5 ≤ p < q` are distinct primes and `A`
is admissible on `[0, (3p + 1)q / 2 - 1]` with no natural-number unique-overlap witness and least
missing difference `d₁ ≤ (p + 1) * q / 2`, then `hasNatDiff A ((p + 1) * q / 2)`. -/
private lemma plus_one_hasDiff_top {p q d₁ : ℕ} (_hp : p.Prime) (_hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p < q) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    {A : Finset ℕ} (hA : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A)
    (hno : ¬ HasUniqueNatOverlapPoint A)
    (hd1_le : d₁ ≤ (p + 1) * q / 2) (hfree1 : ¬ hasNatDiff A d₁)
    (hmin1 : ∀ w : ℕ, 1 ≤ w → w < d₁ → hasNatDiff A w)
    (hsplit : ∀ w : ℕ, 1 ≤ w → w ≤ (3 * p + 1) * q / 2 - 1 → ¬ hasNatDiff A w →
      ((p * q + 1) / 2 ≤ w ∧ w ≤ (p + 1) * q / 2) ∨ p * q ≤ w) :
    hasNatDiff A ((p + 1) * q / 2) := by
  by_contra hnfu
  rcases hA with ⟨hbound, h0, hcard, _, _⟩
  have h5q : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have hodd_pq : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
  set f := (3 * p + 1) * q / 2 - 1
  set u := (p + 1) * q / 2
  have hq_pos : 0 < q := lt_trans (lt_of_lt_of_le (leRfl rfl) hp5) hpq
  have h2u : 2 * u = p * q + q := by
    have h1 : (p + 1) * q = p * q + q := by rw [Nat.add_mul, one_mul]
    have h2 : ((p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    clear * - h1 h2; omega
  have h2f : 2 * (f + 1) = 3 * (p * q) + q := by
    have h1 : (3 * p + 1) * q = 3 * (p * q) + q := by
      rw [← Nat.mul_assoc 3 p q, Nat.add_mul, one_mul]
    have h2 : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    clear * - h1 h2 h5q hq_pos; omega
  have hd1_lo : (p * q + 1) / 2 ≤ d₁ := by
    have hd1_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero (fun e => hfree1 ⟨0, h0, by rwa [e, add_zero]⟩)
    rcases hsplit d₁ hd1_pos (by clear_value f u; clear * - hd1_le h2u h2f h5q; omega) hfree1
        with ⟨h, _⟩ | hge
    · exact h
    · clear_value f u; clear * - hge hd1_le h2u h5q hq_pos; omega
  have hd1_2 : p * q + 1 ≤ 2 * d₁ := by clear * - hd1_lo hodd_pq; omega
  clear hd1_lo hodd_pq; clear_value f u
  let g₃ : ℕ → Finset ℕ := fun r => A ∩ ({r, r + u, r + 2 * u} : Finset ℕ)
  let g₂ : ℕ → Finset ℕ := fun r => A ∩ ({r, r + u} : Finset ℕ)
  have hu_pos : 1 ≤ u := by clear * - h2u hq_pos; omega
  have hle3 : ∀ r ∈ Finset.range (u - q), (g₃ r).card ≤ 2 :=
    fun r _ => (three_chain_le_two hu_pos hnfu r).1
  have hle2 : ∀ r ∈ iccNat (u - q) (u - 1), (g₂ r).card ≤ 1 := fun r _ =>
    Finset.card_le_one.2 (fun a ha b hb => by
      simp only [g₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact absurd ⟨a, ha.1, hb.1⟩ hnfu
      · exact absurd ⟨b, hb.1, ha.1⟩ hnfu
      · rfl)
  have hsubA : A ⊆ (Finset.range (u - q)).biUnion g₃ ∪
      (iccNat (u - q) (u - 1)).biUnion g₂ := by
    intro a ha
    have haf := hbound a ha
    have hrm : a % u < u := Nat.mod_lt a hu_pos
    have hdiv := Nat.div_add_mod a u
    generalize a / u = qa at hdiv
    generalize a % u = ra at hdiv hrm
    have hq_cases : qa = 0 ∨ qa = 1 ∨ qa = 2 := by
      by_contra hc
      have hm := Nat.mul_le_mul_left u (show 3 ≤ qa by clear * - hc; omega)
      clear * - hm hdiv haf h2u h2f; omega
    by_cases hr : ra < u - q
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.2 ⟨ra, Finset.mem_range.2 hr, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      clear * - hq_cases hdiv; rcases hq_cases with rfl | rfl | rfl <;> omega
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨ra, mem_iccNat.2 (by clear * - hr hrm; omega),
        Finset.mem_inter.2 ⟨ha, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      clear * - hq_cases hdiv hr haf h2u h2f; rcases hq_cases with rfl | rfl | rfl <;> omega
  have hsum3_le : (∑ r ∈ Finset.range (u - q), (g₃ r).card) ≤ 2 * (u - q) :=
    (Finset.sum_le_sum hle3).trans
      (by rw [Finset.sum_const, Finset.card_range]; exact le_of_eq (Nat.mul_comm _ 2))
  have hsum2_le : (∑ r ∈ iccNat (u - q) (u - 1), (g₂ r).card) ≤ q :=
    (Finset.sum_le_sum hle2).trans (by
      rw [Finset.sum_const, card_iccNat]
      change (u - 1 + 1 - (u - q)) * 1 ≤ q; clear * - h2u h5q hq_pos; omega)
  have hsum_ge : p * q ≤ (∑ r ∈ Finset.range (u - q), (g₃ r).card) +
      (∑ r ∈ iccNat (u - q) (u - 1), (g₂ r).card) := by
    rw [← hcard]
    exact (Finset.card_le_card hsubA).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have heq3 : ∀ r ∈ Finset.range (u - q), (g₃ r).card = 2 :=
    finset_sum_eq_of_le hle3 (by
      rw [Finset.sum_const, Finset.card_range]
      change _ = (u - q) * 2; clear * - hsum3_le hsum2_le hsum_ge h2u h5q; omega)
  have heq2 : ∀ r ∈ iccNat (u - q) (u - 1), (g₂ r).card = 1 :=
    finset_sum_eq_of_le hle2 (by
      rw [Finset.sum_const, card_iccNat]; change _ = (u - 1 + 1 - (u - q)) * 1
      clear * - hsum3_le hsum2_le hsum_ge h2u h5q hq_pos; omega)
  have hpair_mem : ∀ r : ℕ, u - q ≤ r → r < u → r ∈ A ∨ r + u ∈ A := fun r h1 h2 => by
    rcases Finset.card_pos.1
        (by rw [heq2 r (mem_iccNat.2 ⟨h1, Nat.le_sub_one_of_lt h2⟩)]; exact Nat.one_pos) with
      ⟨x, hx⟩
    simp only [g₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.2.elim (fun e => Or.inl (e ▸ hx.1)) (fun e => Or.inr (e ▸ hx.1))
  set kmin := 2 * (p * q) + 2 * d₁ - (f + 1)
  have hkmin_eq : kmin = 2 * (p * q) + 2 * d₁ - (f + 1) := rfl
  clear_value kmin
  have hd1_pos : 1 ≤ d₁ := by clear * - hd1_2; omega
  have honly : ∀ w : ℕ, 1 ≤ w → w < kmin → ¬ hasNatDiff A w → d₁ ≤ w ∧ w ≤ u := by
    intro w hw1 hwlt hnfw
    have hwf : w ≤ f := by clear * - hwlt hkmin_eq h2f h2u h5q hd1_le; omega
    rcases hsplit w hw1 hwf hnfw with ⟨_, hhi⟩ | hge
    · exact ⟨by by_contra hlt; exact hnfw (hmin1 w hw1 (Nat.lt_of_not_ge hlt)), hhi⟩
    · exfalso
      have hfl := large_gap_floor hbound hd1_pos
        (by clear * - hd1_le h2u h2f h5q hq_pos; omega)
        (by clear * - hd1_2 h2f h5q; omega)
        hfree1 (by rw [hcard]; exact hge) hwf
        (by rw [hcard]; clear * - hd1_le h2u h2f h5q hq_pos; omega) hnfw
      rw [hcard] at hfl; clear * - hfl hwlt hkmin_eq; omega
  by_cases hdu : d₁ = u
  · have hdisj := singleton_mid_gap_disjoint hbound h0 hno hu_pos hnfu
      (fun w h1 h2 hnf => by have hw := honly w h1 h2 hnf; clear * - hw hdu; omega)
      (by clear * - hkmin_eq h2f hdu h5q; omega)
      (by clear * - hkmin_eq h2f h2u hdu h5q; omega)
    rcases hpair_mem (u - q) le_rfl (by clear * - h2u h5q hq_pos; omega) with h1 | h2
    · exact hdisj (u - q) h1 (by clear * - h2u h2f h5q; omega) (by clear * - h2u hq_pos; omega)
    · exact hdisj (u - q + u) h2 (by clear * - h2u h2f h5q; omega)
        (by clear * - h2u hq_pos; omega)
  · have hdu_lt : d₁ < u := lt_of_le_of_ne hd1_le hdu
    set z₀ := 2 * u - d₁
    have hz0_eq : z₀ = 2 * u - d₁ := rfl
    clear_value z₀
    have hmid := zero_interval_forbids_middle (d₁ := d₁) (d₂ := u) (kmin := kmin) (z₀ := z₀)
      hbound h0 hno hd1_pos hdu_lt hnfu honly
      (by clear * - hz0_eq hdu_lt; omega)
      (by clear * - hz0_eq hkmin_eq h2f h2u hd1_2 hdu_lt h5q; omega)
      (by clear * - hz0_eq hkmin_eq h2f h2u hd1_2 hdu_lt h5q; omega)
      (fun w hw1 hw2 hwA =>
        ((three_chain_le_two hu_pos hnfu (w - u)).2
          (heq3 (w - u) (Finset.mem_range.2
            (by clear * - hw2 hz0_eq h2u hd1_2 hdu_lt h5q; omega)))).2.1
          (by rwa [Nat.sub_add_cancel (by clear * - hw1 hz0_eq hdu_lt; omega)]))
    rcases hpair_mem (d₁ - 1) (by clear * - hd1_2 h2u; omega)
        (by clear * - hdu_lt; omega) with h1 | h2
    · exact hmid (d₁ - 1) h1 (by clear * - hd1_2 h2u h2f; omega)
        (by clear * - hd1_pos hdu_lt; omega)
    · exact hmid (d₁ - 1 + u) h2 (by clear * - hd1_2 h2u h2f; omega)
        (by clear * - hd1_pos; omega)

/-- Residue-count contradiction on the canonical two-block model `B₀` for `E_1`, `E_2`, and
`(7, 13)` after lockstep four-chain completion. -/
private lemma plus_one_b0_e2 {p q d₁ s f b₂ : ℕ}
    (hp5 : 5 ≤ p) (hp7 : 7 ≤ p) (hqe : 2 * q = 3 * p + 1)
    (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hs_odd : 2 * d₁ = p * q + s ∧ s % 2 = 1) (h3s_le : 3 * s ≤ q)
    (h2f : 2 * (f + 1) = (3 * p + 1) * q) (h3pq : (3 * p + 1) * q = 3 * (p * q) + q)
    (h5q : 5 * q ≤ p * q)
    (hb₂_eq : 2 * b₂ = 2 * (p * q) + (q - s) ∧ b₂ = p * q + (q - s) / 2)
    (hB0_p : ∀ r < p, q ≤ ((iccNat 0 (d₁ - 1) ∪ iccNat b₂ f).filter (fun x => x % p = r)).card)
    (hB0_q : ∀ j < q,
      ((iccNat 0 (d₁ - 1) ∪ iccNat b₂ f).filter (fun x => x % q = j)).card = p + 1 →
      ∃ b ∈ iccNat 0 (d₁ - 1) ∪ iccNat b₂ f, b % q = j ∧
        q + 1 ≤ ((iccNat 0 (d₁ - 1) ∪ iccNat b₂ f).filter (fun x => x % p = b % p)).card)
    (hB0_p_cnt : ∀ r < p,
      ((iccNat 0 (d₁ - 1) ∪ iccNat b₂ f).filter (fun x => x % p = r)).card =
      q - 1 + (if r < (p + s) / 2 then 1 else 0) +
      (if (r + p - ((q - s) / 2) % p) % p < (p + s) / 2 then 1 else 0)) : False := by
  let B₀ := iccNat 0 (d₁ - 1) ∪ iccNat b₂ f
  set m := (p - 3) / 4
  have hpm : p = 4 * m + 3 ∧ 1 ≤ m := by clear * - hp7 hqe hodd_p hodd_q; omega
  have hqm : q = 6 * m + 5 := by clear * - hpm hqe; omega
  clear_value m
  have hqs_p : ((q - s) / 2) % p = (q - s) / 2 :=
    Nat.mod_eq_of_lt (by clear * - hpm hqm hs_odd; omega)
  by_cases hslt : s ≤ m
  · have hlt_p : (p + s) / 2 < p := by clear * - hpm hslt; omega
    have hge := hB0_p ((p + s) / 2) hlt_p
    rw [hB0_p_cnt ((p + s) / 2) hlt_p, hqs_p, Nat.mod_eq_of_lt
      (show (p + s) / 2 + p - (q - s) / 2 < p by clear * - hpm hqm hs_odd hslt; omega),
      if_neg (Nat.lt_irrefl _),
      if_neg (by clear * - hpm hqm hs_odd hslt; omega)] at hge
    clear * - hge hqm; omega
  · have hj_cnt : (B₀.filter (fun x => x % q = 3 * m + 2)).card = p + 1 := by
      have hd1_pos : 0 < d₁ := by clear * - hs_odd; omega
      have hq_pos : 0 < q := by clear * - hqm; omega
      have hj_lt : 3 * m + 2 < q := by clear * - hqm; omega
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_left.2 (fun _ a b => Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 a).2
          (by clear * - hs_odd h3s_le hb₂_eq h5q; omega)) (mem_iccNat.1 b).1)))]
      have h1 := card_filter_mod_icc 0 d₁ q (3 * m + 2) hd1_pos hq_pos hj_lt
      have h2 := card_filter_mod_icc b₂ d₁ q (3 * m + 2) hd1_pos hq_pos hj_lt
      have hdq : d₁ / q = (p - 1) / 2 ∧ d₁ % q = (q + s) / 2 := by
        refine div_mod_of_eq hq_pos (by clear * - hqm hs_odd h3s_le; omega) ?_
        have hmul : 2 * (((p - 1) / 2) * q) + q = p * q := by
          rw [← Nat.mul_assoc, odd_two_mul_pred_div hodd_p,
            ← Nat.succ_mul, show (p - 1).succ = p by clear * - hp5; omega]
        clear * - hmul hs_odd hqm; omega
      have hb2_q : b₂ % q = (q - s) / 2 := by
        rw [hb₂_eq.2, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by clear * - hqm hs_odd h3s_le; omega)]
      simp only [zero_add, Nat.zero_mod, Nat.sub_zero, hdq.1, hdq.2,
        show (3 * m + 2 + q) % q = 3 * m + 2 by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]] at h1
      rw [show b₂ + d₁ - 1 = f by clear * - hb₂_eq hs_odd h3s_le h2f h3pq; omega,
        hdq.1, hdq.2, hb2_q,
        show (3 * m + 2 + q - (q - s) / 2) % q = 3 * m + 2 - (q - s) / 2 by
          rw [show 3 * m + 2 + q - (q - s) / 2 = (3 * m + 2 - (q - s) / 2) + q by
              clear * - hqm hs_odd; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by clear * - hqm; omega)]] at h2
      rw [h1, h2, if_pos (by clear * - hqm hs_odd; omega),
        if_pos (by clear * - hqm hs_odd h3s_le; omega)]
      clear * - hpm; omega
    rcases hB0_q (3 * m + 2) (by clear * - hqm; omega) hj_cnt with ⟨b, hbB0, hbq, hbp_ge⟩
    clear hj_cnt hB0_p hB0_q
    set k := b / q
    have hbk : b = k * q + (3 * m + 2) := by
      have hd := Nat.div_add_mod b q; rw [Nat.mul_comm, hbq] at hd; exact hd.symm
    clear_value k
    have hkm_le : k % p ≤ 2 * m + 1 := by
      have hmul_b : 2 * ((2 * m + 2) * q) = p * q + q := by
        rw [← Nat.mul_assoc, show 2 * (2 * m + 2) = p + 1 by omega, Nat.add_mul, one_mul]
      rcases Finset.mem_union.1 hbB0 with h1 | h2
      · have hb1 := (mem_iccNat.1 h1).2
        have hk_lt : k < 2 * m + 2 := by
          by_contra hge
          have hle := Nat.mul_le_mul_right q (show 2 * m + 2 ≤ k by clear * - hge; omega)
          clear * - hle hmul_b hb1 hbk hs_odd h3s_le hqm hpm; omega
        rw [Nat.mod_eq_of_lt (show k < p by clear * - hk_lt hpm; omega)]
        clear * - hk_lt; omega
      · have hb2 := mem_iccNat.1 h2
        have hk_ge : p ≤ k := by
          by_contra hlt
          have hle := Nat.mul_le_mul_right q (show k + 1 ≤ p by clear * - hlt; omega)
          rw [Nat.add_mul, one_mul] at hle
          clear * - hle hb2 hbk hb₂_eq h3s_le hqm hpm; omega
        have hk_lt : k < p + (2 * m + 2) := by
          by_contra hge
          have hle := Nat.mul_le_mul_right q (show p + (2 * m + 2) ≤ k by clear * - hge; omega)
          rw [Nat.add_mul] at hle
          clear * - hle hmul_b hb2 hbk h2f h3pq hqm hpm; omega
        rw [show k = (k - p) + p by clear * - hk_ge; omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show k - p < p by clear * - hk_ge hk_lt hpm; omega)]
        clear * - hk_ge hk_lt; omega
    set r := b % p
    have hr_def : r = b % p := rfl
    have hrp : r < p := Nat.mod_lt _ (by clear * - hp5; omega)
    clear_value r
    rw [hB0_p_cnt r hrp, hqs_p] at hbp_ge
    clear hB0_p_cnt hbB0
    have hr_in : r < (p + s) / 2 ∧ (r + p - (q - s) / 2) % p < (p + s) / 2 :=
      ⟨by by_contra c1; rw [if_neg c1] at hbp_ge
          by_cases c2 : (r + p - (q - s) / 2) % p < (p + s) / 2
          · rw [if_pos c2] at hbp_ge; clear * - hbp_ge hqm; omega
          · rw [if_neg c2] at hbp_ge; clear * - hbp_ge hqm; omega,
       by by_contra c2; rw [if_neg c2] at hbp_ge
          by_cases c1 : r < (p + s) / 2
          · rw [if_pos c1] at hbp_ge; clear * - hbp_ge hqm; omega
          · rw [if_neg c1] at hbp_ge; clear * - hbp_ge hqm; omega⟩
    have hr_arc : r ≤ m ∨ (2 * m + 2 ≤ r ∧ r ≤ 3 * m + 1) := by
      by_cases hge : (q - s) / 2 ≤ r
      · right; clear * - hge hr_in hs_odd h3s_le hpm hqm hslt; omega
      · left
        have h2 := hr_in.2
        rw [Nat.mod_eq_of_lt
          (show r + p - (q - s) / 2 < p by clear * - hge hpm hqm hs_odd h3s_le; omega)] at h2
        clear * - h2 hpm hqm hs_odd h3s_le; omega
    have h2b : (2 * r) % p = (k % p + (2 * m + 1)) % p := by
      calc (2 * r) % p = (2 * b) % p := by
            rw [hr_def, Nat.mul_mod 2 (b % p), Nat.mod_mod, ← Nat.mul_mod 2 b]
        _ = (k + (2 * m + 1)) % p := by
            rw [hbk, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 k, Nat.mul_assoc, hqe,
              Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc, Nat.add_mod,
              Nat.mul_mod_left, zero_add, Nat.mod_mod,
              show 2 * (3 * m + 2) = (2 * m + 1) + p by clear * - hpm; omega, ← Nat.add_assoc,
              Nat.add_mod_right]
        _ = (k % p + (2 * m + 1)) % p := by rw [Nat.mod_add_mod]
    rw [Nat.mod_eq_of_lt (show k % p + (2 * m + 1) < p by clear * - hkm_le hpm; omega)] at h2b
    rcases hr_arc with hrm | ⟨hr1, hr2⟩
    · rw [Nat.mod_eq_of_lt (show 2 * r < p by clear * - hrm hpm; omega)] at h2b
      clear * - h2b hrm hkm_le; omega
    · rw [Nat.mod_eq_sub_mod (show p ≤ 2 * r by clear * - hr1 hpm; omega),
        Nat.mod_eq_of_lt (show 2 * r - p < p by clear * - hr1 hr2 hpm; omega)] at h2b
      clear * - h2b hr1 hr2 hkm_le hpm; omega

private lemma plus_one_b0_absurd {p q d₁ s f : ℕ}
    (hcases : (5 ≤ p ∧ q = 3 * p - 2) ∨ (7 ≤ p ∧ 2 * q = 3 * p + 1) ∨ (p = 7 ∧ q = 13))
    (hp5 : 5 ≤ p) (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1)
    (hs_odd : 2 * d₁ = p * q + s ∧ s % 2 = 1) (h3s_le : 3 * s ≤ q)
    (h2f : 2 * (f + 1) = (3 * p + 1) * q) (h3pq : (3 * p + 1) * q = 3 * (p * q) + q)
    (h5q : 5 * q ≤ p * q)
    (hB0_p : ∀ r < p,
      q ≤ ((iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) f).filter
        (fun x => x % p = r)).card)
    (hB0_q : ∀ j < q,
      ((iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) f).filter
        (fun x => x % q = j)).card = p + 1 →
      ∃ b ∈ iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) f, b % q = j ∧
        q + 1 ≤ ((iccNat 0 (d₁ - 1) ∪ iccNat (p * q + (q - s) / 2) f).filter
          (fun x => x % p = b % p)).card) : False := by
  have hpq : p < q := by rcases hcases with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hq3p : q < 3 * p := by rcases hcases with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hcases_h : holdProp _ := hcases; clear hcases
  set b₂ := p * q + (q - s) / 2
  have hb₂_eq : 2 * b₂ = 2 * (p * q) + (q - s) ∧ b₂ = p * q + (q - s) / 2 :=
    ⟨by clear * - hodd_q hs_odd h3s_le; omega, rfl⟩
  clear_value b₂
  let B₀ := iccNat 0 (d₁ - 1) ∪ iccNat b₂ f
  have hB0_p_cnt : ∀ r < p, (B₀.filter (fun x => x % p = r)).card =
      q - 1 + (if r < (p + s) / 2 then 1 else 0) +
      (if (r + p - ((q - s) / 2) % p) % p < (p + s) / 2 then 1 else 0) := by
    intro r hr
    have hd1_pos : 0 < d₁ := by clear * - hs_odd; omega
    have hp_pos : 0 < p := lt_of_lt_of_le (leRfl rfl) hp5
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.disjoint_left.2 (fun _ a b => Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 a).2
        (by clear * - hs_odd h3s_le hb₂_eq h5q; omega)) (mem_iccNat.1 b).1)))]
    have h1 := card_filter_mod_icc 0 d₁ p r hd1_pos hp_pos hr
    have h2 := card_filter_mod_icc b₂ d₁ p r hd1_pos hp_pos hr
    have hdp : d₁ / p = (q - 1) / 2 ∧ d₁ % p = (p + s) / 2 := by
      refine div_mod_of_eq hp_pos (by clear * - hp5 hq3p hodd_p hs_odd h3s_le; omega) ?_
      have hmul : 2 * (((q - 1) / 2) * p) + p = p * q := by
        rw [← Nat.mul_assoc, odd_two_mul_pred_div hodd_q, Nat.mul_comm, ← Nat.mul_succ,
          show (q - 1).succ = q by clear * - hp5 hpq; omega]
      clear * - hmul hs_odd hodd_p; omega
    have hb2_p : b₂ % p = ((q - s) / 2) % p := by
      rw [show b₂ = q * p + (q - s) / 2 by rw [hb₂_eq.2, Nat.mul_comm p q],
        Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    simp only [zero_add, Nat.zero_mod, Nat.sub_zero, hdp.1, hdp.2,
      show (r + p) % p = r by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]] at h1
    rw [show b₂ + d₁ - 1 = f by clear * - hb₂_eq hs_odd h3s_le h2f h3pq; omega,
      hdp.1, hdp.2, hb2_p] at h2
    rw [h1, h2]
    generalize (if r < (p + s) / 2 then 1 else 0) = i1
    generalize (if (r + p - (q - s) / 2 % p) % p < (p + s) / 2 then 1 else 0) = i2
    clear * - hodd_q hp5 hpq; omega
  rcases hcases_h with ⟨_, hqe⟩ | ⟨hp7, hqe⟩ | ⟨rfl, rfl⟩
  · have hge := hB0_p (p - 1) (by clear * - hp5; omega)
    have hqs_p : ((q - s) / 2) % p = (p - s) / 2 - 1 := by
      rw [show (q - s) / 2 = ((p - s) / 2 - 1) + p by
          clear * - hp5 hqe hodd_p hs_odd h3s_le; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - hp5; omega)]
    have hrm : (p - 1 + p - ((p - s) / 2 - 1)) % p = p - (p - s) / 2 := by
      rw [show p - 1 + p - ((p - s) / 2 - 1) = (p - (p - s) / 2) + p by
          clear * - hp5 hqe hodd_p hs_odd h3s_le; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - hp5 hqe hodd_p hs_odd h3s_le; omega)]
    rw [hB0_p_cnt (p - 1) (by clear * - hp5; omega), hqs_p, hrm] at hge
    clear hB0_p_cnt
    rw [if_neg (by clear * - hp5 hqe hodd_p hs_odd h3s_le; omega),
      if_neg (by clear * - hp5 hqe hodd_p hs_odd h3s_le; omega)] at hge
    clear * - hge hp5 hpq; omega
  · exact plus_one_b0_e2 hp5 hp7 hqe hodd_p hodd_q hs_odd h3s_le h2f h3pq h5q
      hb₂_eq hB0_p hB0_q hB0_p_cnt
  · have hs_c : s = 1 ∨ s = 3 := by clear * - hs_odd h3s_le; omega
    rcases hs_c with rfl | rfl
    · have hge := hB0_p 4 (leRfl rfl)
      rw [hB0_p_cnt 4 (leRfl rfl)] at hge; exact absurd hge nofun
    · have hd47 : d₁ = 47 := by clear * - hs_odd; omega
      have hb96' : b₂ = 96 := hb₂_eq.2
      have hf142 : f = 142 := by clear * - h2f; omega
      have hj_cnt : (B₀.filter (fun x => x % 13 = 6)).card = 8 := by
        dsimp only [B₀]; rw [hd47, hb96', hf142, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
            (Finset.disjoint_left.2 (fun _ a b =>
              Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 a).2 (leRfl rfl))
                (mem_iccNat.1 b).1)))]
        exact (congrArg₂ (· + ·)
          (card_filter_mod_icc 0 47 13 6 (leRfl rfl) (leRfl rfl) (leRfl rfl))
          (card_filter_mod_icc 96 47 13 6 (leRfl rfl) (leRfl rfl) (leRfl rfl))).trans rfl
      rcases hB0_q 6 (leRfl rfl) hj_cnt with ⟨b, hbB0, hbq, hbp_ge⟩
      have hbr : b % 7 < 7 := Nat.mod_lt b (leRfl rfl)
      rw [hB0_p_cnt (b % 7) hbr] at hbp_ge
      have hr_le : b % 7 ≤ 2 := by
        have h1 : b % 7 < 5 := by
          by_contra c; rw [if_neg c] at hbp_ge
          split_ifs at hbp_ge <;> exact absurd hbp_ge nofun
        have h2 : (b % 7 + 7 - 5) % 7 < 5 := by
          by_contra c; rw [if_pos h1, if_neg c] at hbp_ge; exact absurd hbp_ge nofun
        clear * - h1 h2; omega
      clear hB0_p_cnt
      rcases Finset.mem_union.1 hbB0 with h1 | h2
      · have hb1 := mem_iccNat.1 h1; rw [hd47] at hb1
        have hbc : b = 6 ∨ b = 19 ∨ b = 32 ∨ b = 45 := by clear * - hb1 hbq; omega
        rcases hbc with rfl | rfl | rfl | rfl <;> exact absurd hr_le nofun
      · have hb2 := mem_iccNat.1 h2
        have hb96 : 96 ≤ b ∧ b ≤ 142 := by clear * - hb2 hb₂_eq h2f h3pq; omega
        have hbc : b = 97 ∨ b = 110 ∨ b = 123 ∨ b = 136 := by clear * - hb96 hbq; omega
        rcases hbc with rfl | rfl | rfl | rfl <;> exact absurd hr_le nofun

/-- Unified `+1` lower bound at `N = (3p + 1)q / 2 - 1`: every admissible set on
`[0, (3p + 1)q / 2 - 1]` has a natural-number unique-overlap witness when `q = 3p - 2` (`p ≥ 5`),
when `2q = 3p + 1` (`p ≥ 7`), and when `(p, q) = (7, 13)`. -/
private lemma plus_one_lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcase : (5 ≤ p ∧ q = 3 * p - 2) ∨ (7 ≤ p ∧ 2 * q = 3 * p + 1) ∨ (p = 7 ∧ q = 13))
    {A : Finset ℕ} (hA : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A) :
    HasUniqueNatOverlapPoint A := by
  have hp5 : 5 ≤ p := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hpq : p < q := by rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hq3p : q < 3 * p := by rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hcase_h : holdProp _ := hcase; clear hcase
  have hodd_p : p % 2 = 1 := prime_odd_of_ge hp (le_trans (leRfl rfl) hp5)
  have hodd_q : q % 2 = 1 := prime_odd_of_ge hq
    (le_trans (leRfl rfl) (le_trans hp5 (Nat.le_of_lt hpq)))
  have h5q : 5 * q ≤ p * q := Nat.mul_le_mul_right q hp5
  have h3pq : (3 * p + 1) * q = 3 * (p * q) + q := by
    rw [← Nat.mul_assoc 3 p q, Nat.add_mul, one_mul]
  set f := (3 * p + 1) * q / 2 - 1
  have h2f : 2 * (f + 1) = (3 * p + 1) * q := by
    have he : ((3 * p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_three_mul_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    clear * - he h3pq h5q hp5 hpq; omega
  have hhalf_eq : 2 * ((p + 1) * q / 2) = p * q + q := by
    have h1 : (p + 1) * q = p * q + q := by rw [Nat.add_mul, one_mul]
    have h2 : ((p + 1) * q) % 2 = 0 := by
      rw [Nat.mul_mod, odd_add_one_mod hodd_p, zero_mul, Nat.zero_mod]
    clear * - h1 h2; omega
  by_cases hfmem : f ∈ A
  · by_contra hno
    have hbound := hA.1
    have h0 := hA.2.1
    have hcard := hA.2.2.1
    have hmodq := hA.2.2.2.2
    rcases least_missing_natDiff hbound h0 hno with ⟨d₁, hd1, h2d1, hfree1, hmin1⟩
    have hsplit_all : ∀ u : ℕ, 1 ≤ u → u ≤ f → ¬ hasNatDiff A u →
        ((p * q + 1) / 2 ≤ u ∧ u ≤ (p + 1) * q / 2) ∨ p * q ≤ u := by
      intro u hu1 huf hnfu
      rcases odd_prime_gap_split (le_trans (leRfl rfl) hp5) hodd_p hodd_q hpq
          (by clear_value f; clear * - h2f h3pq; omega)
          (by rintro rfl; exact absurd hp5 nofun) hbound hcard hu1 huf hnfu with ⟨h1, h2⟩ | hge
      · exact Or.inl ⟨h1, by clear_value f; clear * - h2 h2f h3pq hhalf_eq; omega⟩
      · exact Or.inr hge
    have hd1_mid : (p * q + 1) / 2 ≤ d₁ ∧ d₁ ≤ (p + 1) * q / 2 := by
      rcases hsplit_all d₁ hd1 (by clear_value f; clear * - h2d1; omega) hfree1 with hm | hge
      · exact hm
      · clear_value f; clear * - hge h2d1 h2f h3pq h5q; omega
    have htop : hasNatDiff A ((p + 1) * q / 2) :=
      plus_one_hasDiff_top hp hq hp5 hpq hodd_p hodd_q hA hno hd1_mid.2 hfree1 hmin1 hsplit_all
    have hd1_lt : d₁ < (p + 1) * q / 2 :=
      lt_of_le_of_ne hd1_mid.2 (fun e => hfree1 (e ▸ htop))
    let G₁ := (iccNat ((p * q + 1) / 2) ((p + 1) * q / 2 - 1)).filter (fun u => ¬ hasNatDiff A u)
    have hd1_G1 : d₁ ∈ G₁ :=
      Finset.mem_filter.2 ⟨mem_iccNat.2 ⟨hd1_mid.1, Nat.le_sub_one_of_lt hd1_lt⟩, hfree1⟩
    set d₂ := G₁.max' ⟨d₁, hd1_G1⟩
    have hd2_mem := Finset.mem_filter.1 (Finset.max'_mem G₁ ⟨d₁, hd1_G1⟩)
    have hd2_b : d₁ ≤ d₂ ∧ d₂ < (p + 1) * q / 2 ∧ ¬ hasNatDiff A d₂ :=
      ⟨Finset.le_max' G₁ d₁ hd1_G1,
       Nat.lt_of_le_of_lt (mem_iccNat.1 hd2_mem.1).2
         (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hd1_lt) Nat.one_pos),
       hd2_mem.2⟩
    have hd2_ge : ∀ u ∈ G₁, u ≤ d₂ := fun u hu => Finset.le_max' G₁ u hu
    clear_value d₂; clear hd1_G1 hd2_mem
    set kmin := 2 * (p * q) + 2 * d₁ - (f + 1)
    have hkmin_eq : kmin = 2 * (p * q) + 2 * d₁ - (f + 1) := rfl
    have hf_def : f = (3 * p + 1) * q / 2 - 1 := rfl
    clear_value kmin f
    have honly : ∀ u : ℕ, 1 ≤ u → u < kmin → ¬ hasNatDiff A u → d₁ ≤ u ∧ u ≤ d₂ := by
      intro u hu1 hult hnfu
      have huf : u ≤ f := by clear * - hult hkmin_eq h2f h3pq h5q hhalf_eq hd1_lt; omega
      rcases hsplit_all u hu1 huf hnfu with ⟨h1, h2⟩ | hge
      · have hlt_top : u < (p + 1) * q / 2 := lt_of_le_of_ne h2 (fun e => hnfu (e ▸ htop))
        have huG1 : u ∈ G₁ :=
          Finset.mem_filter.2 ⟨mem_iccNat.2 ⟨h1, Nat.le_sub_one_of_lt hlt_top⟩, hnfu⟩
        exact ⟨by by_contra hlt; exact hnfu (hmin1 u hu1 (Nat.lt_of_not_ge hlt)), hd2_ge u huG1⟩
      · exfalso
        have hfl := large_gap_floor hbound hd1 (by clear * - h2d1; omega)
          (by clear * - h2f h3pq h5q hd1_mid; omega)
          hfree1 (by rw [hcard]; exact hge) huf
          (by rw [hcard]; clear * - h2f h3pq h5q hhalf_eq hd1_lt; omega) hnfu
        rw [hcard] at hfl; clear * - hfl hult hkmin_eq; omega
    have hmid_empty : ∀ z ∈ A, f + 1 ≤ z + d₁ + d₂ → z < d₁ + d₂ → False := by
      by_cases h12 : d₁ = d₂
      · have hover2 : 2 * d₁ + f + 1 ≤ 2 * kmin := by
          clear * - h2f h3pq h5q hd1_mid hkmin_eq; omega
        intro z hz ha hb
        exact singleton_mid_gap_disjoint hbound h0 hno hd1 hfree1
          (fun u h1 h2 hnf => by have hu := honly u h1 h2 hnf; clear * - hu h12; omega)
          (by clear * - h2f h3pq h5q hkmin_eq; omega) hover2
          z hz (by clear * - ha h12; omega) (by clear * - hb h12; omega)
      · have hrig := wd_rigidity (δ := 1) (le_trans (leRfl rfl) hp5) hodd_p hodd_q le_rfl
          hd1_mid.1 hd1_lt (fun x hx => by
            have hbx := hbound x hx; clear * - hbx hf_def h2f h3pq h5q; omega) hmodq hfree1
        dsimp only at hrig
        by_cases hbig : 7 ≤ p ∨ 35 ≤ d₁
        · set z₀ := (p + 2) * q - d₂
          have hp2q : (p + 2) * q = p * q + 2 * q := by rw [Nat.add_mul]
          have hlo2 : d₂ + f + 1 ≤ z₀ + (d₂ - d₁) + kmin := by
            clear * - hp2q h2f h3pq h5q hkmin_eq hhalf_eq hd1_mid hd1_lt hd2_b; omega
          have hhi2 : z₀ + (d₂ - d₁) ≤ kmin - d₂ := by
            by_cases hp7 : 7 ≤ p
            · have h7q : 7 * q ≤ p * q := Nat.mul_le_mul_right q hp7
              clear * - h7q hp2q h2f h3pq hkmin_eq hhalf_eq hd1_mid hd1_lt hd2_b; omega
            · have hd35 : 35 ≤ d₁ := hbig.resolve_left hp7
              have hpq' : p = 5 ∧ q = 13 := by
                clear * - hcase_h hp5 hodd_p hp7
                rcases hcase_h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              have hval : p * q = 65 ∧ (3 * p + 1) * q = 208 := by
                rw [hpq'.1, hpq'.2]; exact ⟨rfl, rfl⟩
              have hz : z₀ = 91 - d₂ := by
                have : z₀ = (p + 2) * q - d₂ := rfl
                rw [hp2q, hval.1, hpq'.2] at this; clear * - this; omega
              clear_value z₀
              clear * - hpq' hval hz h2f hkmin_eq hhalf_eq hd1_mid hd1_lt hd2_b hd35; omega
          have hz0_eq : z₀ = (p + 2) * q - d₂ := rfl
          clear_value z₀
          exact zero_interval_forbids_middle hbound h0 hno hd1
            (lt_of_le_of_ne hd2_b.1 h12) hd2_b.2.2 honly
            (by clear * - hz0_eq hp2q hhalf_eq hd2_b; omega) hlo2 hhi2 (fun w hw1 hw2 hwA =>
              hd2_b.2.2 ⟨w, hwA, by
                have hin := hrig.1 (p + 2) (by clear * -; omega) (by clear * - hp5; omega)
                  (w - z₀) (by clear * - hw1 hw2 hd2_b; omega)
                rwa [show w + d₂ = (p + 2) * q + (w - z₀) by
                  clear * - hw1 hz0_eq hp2q hhalf_eq hd2_b; omega]⟩)
        · have hpq513 : p = 5 ∧ q = 13 := by
            clear * - hcase_h hp5 hodd_p hbig
            rcases hcase_h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          rcases hpq513 with ⟨rfl, rfl⟩
          have hd513 : 33 ≤ d₁ ∧ d₁ ≤ 34 ∧ d₁ < d₂ ∧ d₂ ≤ 38 := by
            clear * - hd1_mid hd2_b h12 hbig; omega
          have h11_15 : ∀ y : ℕ, 11 ≤ y → y ≤ 10 + (d₂ - d₁) → y ∈ A := by
            intro y hy1 hy2
            by_cases hy12 : y ≤ 12
            · have hin := hrig.2.1 0 (Nat.zero_le _)
                (y - (13 - (39 - d₁))) (by clear * - hy1 hy12 hd513; omega)
              rwa [show 0 * 13 + (13 - (39 - d₁) + (y - (13 - (39 - d₁)))) = y by
                clear * - hy1 hd513; omega] at hin
            · have htop_in : 6 * 13 + (y + 2 * d₁ - 78) ∈ A :=
                hrig.1 6 (leRfl rfl) (leRfl rfl) (y + 2 * d₁ - 78)
                  (by clear * - hy12 hy2 hd513; omega)
              have hnot_yd : 1 * 13 + (y - 13) + d₁ ∉ A := fun hyd =>
                hfree1 ⟨1 * 13 + (y - 13) + d₁, hyd, by
                  rwa [show 1 * 13 + (y - 13) + d₁ + d₁ = 6 * 13 + (y + 2 * d₁ - 78) by
                    clear * - hy12 hd513; omega]⟩
              have hiff := (hrig.2.2.2 1 (leRfl rfl) (y - 13)
                (by clear * - hy12 hy2 hd513; omega) nofun).1
              have hya : 1 * 13 + (y - 13) ∈ A := by
                by_contra hny; exact hnot_yd (hiff hny)
              rwa [show 1 * 13 + (y - 13) = y by clear * - hy12; omega] at hya
          exact zero_interval_forbids_middle hbound h0 hno hd1 hd513.2.2.1 hd2_b.2.2 honly
            (z₀ := 11 + d₂) (Nat.le_add_left _ _)
            (by clear * - hd513 hkmin_eq hf_def; omega)
            (by clear * - hd513 hkmin_eq hf_def; omega) (fun w hw1 hw2 hwA =>
              hd2_b.2.2 ⟨w - d₂, h11_15 (w - d₂) (by clear * - hw1; omega)
                (by clear * - hw2; omega),
                by rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hw1)]⟩)
    set s := 2 * d₁ - p * q
    have hs_odd : s % 2 = 1 ∧ 2 * d₁ = p * q + s := by
      have hpq1 : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hodd_p, hodd_q]
      clear * - hd1_mid hpq1; omega
    clear_value s
    have h3s_le : 3 * s ≤ q - 2 := by
      by_cases hlt : 3 * s ≤ q
      · have hne : 3 * s ≠ q := fun heq =>
          (hq.eq_one_or_self_of_dvd 3 ⟨s, heq.symm⟩).elim nofun
            (fun e => by clear * - e hp5 hpq; omega)
        clear * - hlt hne hodd_q hs_odd; omega
      · exfalso
        set L₀ := f + 1 - d₁ - d₂ with hL0_def
        clear_value L₀
        have hLb : 1 ≤ L₀ ∧ L₀ < d₁ ∧ L₀ ≤ f + 1 ∧ 2 * L₀ < d₁ + d₂ := by
          clear * - hlt hs_odd h2f h3pq h5q hhalf_eq hd1_lt hd2_b hL0_def; omega
        have hsub : A ⊆ iccNat 0 (L₀ - 1) ∪ iccNat (f + 1 - L₀) f := fun z hz => by
          have hzf := hbound z hz
          by_cases h1 : z < L₀
          · exact Finset.mem_union_left _ (mem_iccNat.2 ⟨Nat.zero_le _, by clear * - h1; omega⟩)
          · by_cases h2 : z < d₁ + d₂
            · exact False.elim (hmid_empty z hz (by clear * - h1 hL0_def; omega) h2)
            · exact Finset.mem_union_right _
                (mem_iccNat.2 ⟨by clear * - h2 hL0_def hLb; omega, hzf⟩)
        have h2L : p * q ≤ 2 * L₀ := by
          have hcl := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (le_of_eq (by rw [card_iccNat, card_iccNat])))
          rw [hcard] at hcl; clear * - hcl hLb; omega
        rcases hmin1 L₀ hLb.1 hLb.2.1 with ⟨a, ha, haL⟩
        have hLlt : 2 * L₀ < f + 1 - L₀ := by
          clear * - h2L hLb hL0_def; omega
        rcases Finset.mem_union.1 (hsub ha) with c1 | c1 <;>
          rcases Finset.mem_union.1 (hsub haL) with c2 | c2 <;>
          (rw [mem_iccNat] at c1 c2; clear * - c1 c2 hLb hLlt; omega)
    have hmid_weak : ∀ z ∈ A, z ≤ f - 2 * d₁ ∨ 2 * d₁ ≤ z := fun z hz => by
      by_cases h1 : z ≤ f - 2 * d₁
      · exact Or.inl h1
      · by_cases h2 : 2 * d₁ ≤ z
        · exact Or.inr h2
        · exact False.elim (hmid_empty z hz
            (by clear * - h1 hd2_b h2f h3pq h5q hhalf_eq hd1_lt; omega)
            (by clear * - h2 hd2_b; omega))
    have hA_f : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 1) A := hf_def ▸ hA
    have hmw_f : ∀ z ∈ A, z ≤ (3 * p + 1) * q / 2 - 1 - 2 * d₁ ∨ 2 * d₁ ≤ z := hf_def ▸ hmid_weak
    rcases four_chain_completion_obstruction hp5 hodd_p hodd_q hs_odd.1 hs_odd.2 h3s_le
        hA_f hfree1 hmw_f with ⟨hB0_p, hB0_q⟩
    rw [← hf_def] at hB0_p hB0_q
    clear hA_f hmw_f hf_def hsplit_all honly hmid_empty hmid_weak hmin1 hd2_ge G₁
    exact plus_one_b0_absurd hcase_h hp5 hodd_p hodd_q ⟨hs_odd.2, hs_odd.1⟩
      (by clear * - h3s_le; omega) h2f h3pq h5q hB0_p hB0_q
  · have hA' : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 2) A :=
      ⟨fun a ha => by
        have c1 := hA.1 a ha; have c2 : a ≠ f := fun h => hfmem (h ▸ ha)
        clear * - c1 c2; omega, hA.2⟩
    exact odd_prime_universal_lower hp hq (le_trans (leRfl rfl) hp5) hpq hA'

/-! ### Section 7: The unique sporadic `+2` threshold `N(7, 13) = 143` -/

/-- Explicit non-two-block four-chain counterexample establishing `N(7, 13) ≤ 143`:
`A* = ([0, 45] \ {1, 35, 44}) ∪ {48, 96} ∪ [98, 142] ∪ {144}` lies in `[0, 144]`, has `|A*| = 91`,
`0 ∈ A*`, is uniform mod `7` and `13`, has exact missing differences `{47, 49, 143}` in `[1, 144]`,
and admits no integer `x` with unique overlap. -/
private lemma sporadic_7_13_upper :
    ∃ A : Finset ℕ, IsUniformPrimeSet 7 13 144 A ∧ ¬ HasUniqueOverlapPoint A := by
  let L : Finset ℕ := (((iccNat 0 45).erase 1).erase 35).erase 44
  let R : Finset ℕ := iccNat 98 142
  let E : Finset ℕ := {48, 96, 144}
  let A : Finset ℕ := L ∪ R ∪ E
  have hmem : ∀ n, n ∈ A ↔ (n ≤ 45 ∧ n ≠ 1 ∧ n ≠ 35 ∧ n ≠ 44) ∨
      (98 ≤ n ∧ n ≤ 142) ∨ (n = 48 ∨ n = 96 ∨ n = 144) := fun n => by
    simp only [A, L, R, E, Finset.mem_union, Finset.mem_erase, mem_iccNat,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun g => g.elim
        (fun a => Or.inl ⟨a.2.2.2.2, a.2.2.1, a.2.1, a.1⟩) (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
      fun h => h.elim (fun a => Or.inl (Or.inl ⟨a.2.2.2, a.2.2.1, a.2.1, Nat.zero_le _, a.1⟩))
        (fun g => g.elim (Or.inl ∘ Or.inr) Or.inr)⟩
  have hdLR : Disjoint L R := Finset.disjoint_left.2 (fun _ a b => by
    have ha := (mem_iccNat.1 (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a)))).2
    exact Nat.not_le_of_gt (lt_of_le_of_lt ha (leRfl rfl)) (mem_iccNat.1 b).1)
  have hdE : Disjoint (L ∪ R) E := Finset.disjoint_left.2 (fun _ a b => by
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at b
    rcases Finset.mem_union.1 a with ha | ha
    · have h1 := (mem_iccNat.1 (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)))).2
      clear * - h1 b; omega
    · have h1 := mem_iccNat.1 ha; clear * - h1 b; omega)
  have hcardA : A.card = 91 := by
    rw [Finset.card_union_of_disjoint hdE, Finset.card_union_of_disjoint hdLR]
    dsimp only [L, R, E]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨(nofun : 44 ≠ 35),
        Finset.mem_erase.2 ⟨(nofun : 44 ≠ 1), mem_iccNat.2 ⟨Nat.zero_le _, leRfl rfl⟩⟩⟩),
      Finset.card_erase_of_mem
        (Finset.mem_erase.2 ⟨(nofun : 35 ≠ 1), mem_iccNat.2 ⟨Nat.zero_le _, leRfl rfl⟩⟩),
      Finset.card_erase_of_mem (mem_iccNat.2 ⟨Nat.zero_le _, leRfl rfl⟩), card_iccNat, card_iccNat,
      Finset.card_insert_of_notMem (by simp : (48 : ℕ) ∉ ({96, 144} : Finset ℕ)),
      Finset.card_insert_of_notMem (by simp : (96 : ℕ) ∉ ({144} : Finset ℕ)),
      Finset.card_singleton]
  have hpart : ∀ m r : ℕ, (A.filter (fun a => a % m = r)).card +
      (({1, 35, 44} : Finset ℕ).filter (fun a => a % m = r)).card =
      ((iccNat 0 45).filter (fun a => a % m = r)).card +
      (R.filter (fun a => a % m = r)).card + (E.filter (fun a => a % m = r)).card := fun m r => by
    have hL : L ∪ ({1, 35, 44} : Finset ℕ) = iccNat 0 45 := by
      ext x; simp only [L, Finset.mem_union, Finset.mem_erase, mem_iccNat,
        Finset.mem_insert, Finset.mem_singleton]; clear * -; omega
    have hdL : Disjoint L ({1, 35, 44} : Finset ℕ) := Finset.disjoint_left.2 (fun _ a b => by
      simp only [L, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at a b
      rcases b with rfl | rfl | rfl
      · exact a.2.2.1 rfl
      · exact a.2.1 rfl
      · exact a.1 rfl)
    have hcL : (L.filter (fun a => a % m = r)).card +
        (({1, 35, 44} : Finset ℕ).filter (fun a => a % m = r)).card =
        ((iccNat 0 45).filter (fun a => a % m = r)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdL),
        ← Finset.filter_union, hL]
    dsimp only [A]
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdE),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdLR)]
    clear * - hcL; omega
  have h1card : ∀ (a m r : ℕ) (S : Finset ℕ), a ∉ S →
      ((insert a S).filter (fun x => x % m = r)).card =
      (if a % m = r then 1 else 0) + (S.filter (fun x => x % m = r)).card :=
    fun a m r S hnot => by
      rw [Finset.filter_insert]; split_ifs
      · rw [Finset.card_insert_of_notMem (fun g => hnot (Finset.mem_of_mem_filter _ g)),
          Nat.add_comm]
      · rw [zero_add]
  have h3card : ∀ (a b c m r : ℕ), a ≠ b → a ≠ c → b ≠ c →
      (({a, b, c} : Finset ℕ).filter (fun x => x % m = r)).card =
      (if a % m = r then 1 else 0) + ((if b % m = r then 1 else 0) +
        (if c % m = r then 1 else 0)) := fun a b c m r h1 h2 h3 => by
    rw [h1card a m r {b, c} (by simp [h1, h2]), h1card b m r {c} (by simp [h3]),
      show ({c} : Finset ℕ) = insert c ∅ from rfl, h1card c m r ∅ (Finset.notMem_empty c),
      Finset.filter_empty, Finset.card_empty, add_zero]
  have hadm : IsUniformPrimeSet 7 13 144 A := by
    refine ⟨fun a ha => by have h := (hmem a).1 ha; clear * - h; omega,
      (hmem 0).2 (Or.inl ⟨Nat.zero_le _, nofun, nofun, nofun⟩), hcardA,
      fun r hr => ?_, fun r hr => ?_⟩
    · have hp := hpart 7 r
      rw [card_filter_mod_icc 0 46 7 r (leRfl rfl) (leRfl rfl) hr,
        card_filter_mod_icc 98 45 7 r (leRfl rfl) (leRfl rfl) hr,
        h3card 1 35 44 7 r nofun nofun nofun, h3card 48 96 144 7 r nofun nofun nofun] at hp
      generalize (A.filter (fun a => a % 7 = r)).card = c at hp ⊢
      clear * - hr hp
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 by clear * - hr; omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.add_right_cancel hp
    · have hp := hpart 13 r
      rw [card_filter_mod_icc 0 46 13 r (leRfl rfl) (leRfl rfl) hr,
        card_filter_mod_icc 98 45 13 r (leRfl rfl) (leRfl rfl) hr,
        h3card 1 35 44 13 r nofun nofun nofun, h3card 48 96 144 13 r nofun nofun nofun] at hp
      generalize (A.filter (fun a => a % 13 = r)).card = c at hp ⊢
      clear * - hr hp
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
          r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 by clear * - hr; omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.add_right_cancel hp
  have hdiff : ∀ z : ℤ, inDiff A z ↔
      z.natAbs ≤ 144 ∧ z.natAbs ≠ 47 ∧ z.natAbs ≠ 49 ∧ z.natAbs ≠ 143 := fun z => by
    rw [inDiff_nat_abs]; set d := z.natAbs; constructor
    · rintro ⟨b, hb, c, hc, hbc⟩
      have hb' := (hmem b).1 hb; have hc' := (hmem c).1 hc
      have hbd : d = b - c ∧ c ≤ b := by clear_value d; clear * - hbc; omega
      clear_value d
      refine ⟨by clear * - hb' hc' hbd; omega, ?_, ?_, ?_⟩
      · rintro rfl; clear * - hb' hc' hbd; omega
      · rintro rfl; clear * - hb' hc' hbd; omega
      · rintro rfl; clear * - hb' hc' hbd; omega
    · rintro ⟨hd, h47, h49, h143⟩
      have hwit : ∀ c : ℕ, c ∈ A → c + d ∈ A → inDiff A (d : ℤ) := fun c h1 h2 =>
        ⟨c + d, h2, c, h1, by clear_value d; clear * -; omega⟩
      clear_value d
      by_cases c1 : d ≤ 44 ∨ d = 46
      · exact hwit 98 ((hmem 98).2 (Or.inr (Or.inl ⟨leRfl rfl, leRfl rfl⟩)))
          ((hmem _).2 (by clear * - c1; omega))
      · by_cases c2 : 50 ≤ d ∧ d ≤ 94
        · exact hwit 48 ((hmem 48).2 (Or.inr (Or.inr (Or.inl rfl))))
            ((hmem _).2 (by clear * - c2; omega))
        · by_cases c3 : d = 95
          · subst c3; exact hwit 45 ((hmem 45).2 (Or.inl ⟨leRfl rfl, nofun, nofun, nofun⟩))
              ((hmem 140).2 (Or.inr (Or.inl ⟨leRfl rfl, leRfl rfl⟩)))
          · by_cases c4 : d = 97
            · subst c4; exact hwit 2 ((hmem 2).2 (Or.inl ⟨leRfl rfl, nofun, nofun, nofun⟩))
                ((hmem 99).2 (Or.inr (Or.inl ⟨leRfl rfl, leRfl rfl⟩)))
            · exact hwit 0 hadm.2.1 ((hmem _).2 (by
                rw [zero_add]; clear * - hd h47 h49 h143 c1 c2 c3 c4; omega))
  refine ⟨A, hadm, not_hasUniqueOverlapPoint_of_no_singleton
    (by rw [hcardA]; exact leRfl rfl) (fun x => ?_)⟩
  have hbad : ∀ a₁ a₂ : ℕ, a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ →
      ¬ ((x - (a₁ : ℤ)).natAbs ≤ 144 ∧ (x - (a₁ : ℤ)).natAbs ≠ 47 ∧
          (x - (a₁ : ℤ)).natAbs ≠ 49 ∧ (x - (a₁ : ℤ)).natAbs ≠ 143) →
      ¬ ((x - (a₂ : ℤ)).natAbs ≤ 144 ∧ (x - (a₂ : ℤ)).natAbs ≠ 47 ∧
          (x - (a₂ : ℤ)).natAbs ≠ 49 ∧ (x - (a₂ : ℤ)).natAbs ≠ 143) →
      ∃ b₁ ∈ A, ∃ b₂ ∈ A, b₁ ≠ b₂ ∧ ¬ inDiff A (x - (b₁ : ℤ)) ∧ ¬ inDiff A (x - (b₂ : ℤ)) :=
    fun a₁ a₂ h1 h2 hne n1 n2 =>
      ⟨a₁, h1, a₂, h2, hne, fun g => n1 ((hdiff _).1 g), fun g => n2 ((hdiff _).1 g)⟩
  have hmA : ∀ a : ℕ, ((a ≤ 45 ∧ a ≠ 1 ∧ a ≠ 35 ∧ a ≠ 44) ∨
      (98 ≤ a ∧ a ≤ 142) ∨ (a = 48 ∨ a = 96 ∨ a = 144)) → a ∈ A := fun a h => (hmem a).2 h
  have h0A : 0 ∈ A := hadm.2.1
  have h2A : 2 ∈ A := hmA 2 (Or.inl ⟨leRfl rfl, nofun, nofun, nofun⟩)
  have h3A : 3 ∈ A := hmA 3 (Or.inl ⟨leRfl rfl, nofun, nofun, nofun⟩)
  have h45A : 45 ∈ A := hmA 45 (Or.inl ⟨leRfl rfl, nofun, nofun, nofun⟩)
  have h48A : 48 ∈ A := hmA 48 (Or.inr (Or.inr (Or.inl rfl)))
  have h96A : 96 ∈ A := hmA 96 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h99A : 99 ∈ A := hmA 99 (Or.inr (Or.inl ⟨leRfl rfl, leRfl rfl⟩))
  have h141A : 141 ∈ A := hmA 141 (Or.inr (Or.inl ⟨leRfl rfl, leRfl rfl⟩))
  have h142A : 142 ∈ A := hmA 142 (Or.inr (Or.inl ⟨leRfl rfl, leRfl rfl⟩))
  have h144A : 144 ∈ A := hmA 144 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  by_cases hlo : x ≤ -3
  · exact Or.inr (hbad 142 144 h142A h144A nofun
      (by clear * - hlo; omega) (by clear * - hlo; omega))
  · by_cases hhi : 147 ≤ x
    · exact Or.inr (hbad 0 2 h0A h2A nofun (by clear * - hhi; omega) (by clear * - hhi; omega))
    · by_cases hmid : 51 ≤ x ∧ x ≤ 93
      · set n := x.toNat
        exact Or.inr (hbad (n + 47) (n + 49)
          (hmA _ (Or.inr (Or.inl (by clear * - hmid; omega))))
          (hmA _ (Or.inr (Or.inl (by clear * - hmid; omega))))
          (by clear * -; omega) (by clear * - hmid; omega) (by clear * - hmid; omega))
      · by_cases hxA : 0 ≤ x ∧ x.toNat ∈ A
        · exact Or.inl (fun a ha => ⟨x.toNat, hxA.2, a, ha, by clear * - hxA; omega⟩)
        · by_cases hx3 : x = 35 ∨ x = 44 ∨ x = 46
          · exact Or.inl (fun a ha => (hdiff _).2 (by
              have ha' := (hmem a).1 ha; clear * - hx3 ha'; omega))
          · have h12 : x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 47 ∨ x = 49 ∨ x = 50 ∨
                x = 94 ∨ x = 95 ∨ x = 97 ∨ x = 143 ∨ x = 145 ∨ x = 146 := by
              by_cases hs50 : x ≤ 50
              · by_contra hnot; apply hxA
                have hnn : 0 ≤ x := by clear * - hlo hnot; omega
                exact ⟨hnn, hmA x.toNat (by clear * - hnn hs50 hx3 hnot; omega)⟩
              · by_contra hnot; apply hxA
                have hnn : 0 ≤ x := by clear * - hs50; omega
                exact ⟨hnn, hmA x.toNat (by clear * - hs50 hhi hmid hnot; omega)⟩
            rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (hbad 45 144 h45A h144A nofun (fun g => g.2.1 rfl)
                (fun g => absurd g.1 nofun))
            · exact Or.inr (hbad 48 142 h48A h142A nofun (fun g => g.2.2.1 rfl)
                (fun g => g.2.2.2 rfl))
            · exact Or.inr (hbad 48 144 h48A h144A nofun (fun g => g.2.1 rfl)
                (fun g => g.2.2.2 rfl))
            · exact Or.inr (hbad 0 96 h0A h96A nofun (fun g => g.2.1 rfl) (fun g => g.2.2.1 rfl))
            · exact Or.inr (hbad 0 2 h0A h2A nofun (fun g => g.2.2.1 rfl) (fun g => g.2.1 rfl))
            · exact Or.inr (hbad 3 99 h3A h99A nofun (fun g => g.2.1 rfl) (fun g => g.2.2.1 rfl))
            · exact Or.inr (hbad 45 141 h45A h141A nofun (fun g => g.2.2.1 rfl)
                (fun g => g.2.1 rfl))
            · exact Or.inr (hbad 48 142 h48A h142A nofun (fun g => g.2.1 rfl) (fun g => g.2.1 rfl))
            · exact Or.inr (hbad 48 144 h48A h144A nofun (fun g => g.2.2.1 rfl)
                (fun g => g.2.1 rfl))
            · exact Or.inr (hbad 0 96 h0A h96A nofun (fun g => g.2.2.2 rfl) (fun g => g.2.1 rfl))
            · exact Or.inr (hbad 0 2 h0A h2A nofun (fun g => absurd g.1 nofun)
                (fun g => g.2.2.2 rfl))
            · exact Or.inr (hbad 0 3 h0A h3A nofun (fun g => absurd g.1 nofun)
                (fun g => g.2.2.2 rfl))

/-- Helper counting `A` inside a union of `1`-capped pairs `{u, u + d}` and a singleton set `S`
with slack `1`: if `|A ∩ W| + 1 = S.card + P.card`, then for any disjoint `B₁, B₂ ⊆ S`, either
`B₁ ⊆ A` or `B₂ ⊆ A`. -/
private lemma slack_one_two_blocks {A W S P B₁ B₂ : Finset ℕ} {d : ℕ}
    (hfree : ¬ hasNatDiff A d)
    (hB1 : B₁ ⊆ S) (hB2 : B₂ ⊆ S) (hBdisj : Disjoint B₁ B₂)
    (hcover : ∀ w ∈ W, w ∈ S ∨ ∃ u ∈ P, w = u ∨ w = u + d)
    (hcard : (A ∩ W).card + 1 = S.card + P.card) :
    B₁ ⊆ A ∨ B₂ ⊆ A := by
  by_contra hboth
  have hn1 : ∃ x₁ ∈ B₁, x₁ ∉ A := by
    by_contra h; exact hboth (Or.inl (fun x hx => by by_contra hna; exact h ⟨x, hx, hna⟩))
  have hn2 : ∃ x₂ ∈ B₂, x₂ ∉ A := by
    by_contra h; exact hboth (Or.inr (fun x hx => by by_contra hna; exact h ⟨x, hx, hna⟩))
  rcases hn1 with ⟨x₁, hx₁, hna₁⟩
  rcases hn2 with ⟨x₂, hx₂, hna₂⟩
  have hne : x₁ ≠ x₂ := fun h => Finset.disjoint_left.1 hBdisj hx₁ (h ▸ hx₂)
  have hAS_sub : A ∩ S ⊆ (S.erase x₁).erase x₂ := fun z hz => by
    rcases Finset.mem_inter.1 hz with ⟨hzA, hzS⟩
    refine Finset.mem_erase.2 ⟨fun h => hna₂ (h ▸ hzA),
      Finset.mem_erase.2 ⟨fun h => hna₁ (h ▸ hzA), hzS⟩⟩
  have hAS_card : (A ∩ S).card + 2 ≤ S.card := by
    have hc := Finset.card_le_card hAS_sub
    have hx1S : x₁ ∈ S := hB1 hx₁
    have hx2S : x₂ ∈ S.erase x₁ := Finset.mem_erase.2 ⟨hne.symm, hB2 hx₂⟩
    rw [Finset.card_erase_of_mem hx2S, Finset.card_erase_of_mem hx1S] at hc
    have : 2 ≤ S.card := by
      have hsub2 : ({x₁, x₂} : Finset ℕ) ⊆ S := fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact hx1S
        · exact Finset.mem_singleton.1 hz' ▸ hB2 hx₂
      have := Finset.card_le_card hsub2
      rwa [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at this
    omega
  let f : ℕ → Finset ℕ := fun u => A ∩ ({u, u + d} : Finset ℕ)
  have hsubW : A ∩ W ⊆ (A ∩ S) ∪ P.biUnion f := fun z hz => by
    rcases Finset.mem_inter.1 hz with ⟨hzA, hzW⟩
    rcases hcover z hzW with hzS | ⟨u, hu, hzu⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hzA, hzS⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu,
        Finset.mem_inter.2
          ⟨hzA, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hzu⟩⟩)
  have hP_le : (P.biUnion f).card ≤ P.card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun u _ => ?_)).trans
      (by rw [Finset.sum_const]; exact le_of_eq (Nat.mul_one P.card)))
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    simp only [f, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
    · rfl
    · exact absurd ⟨a, ha.1, hb.1⟩ hfree
    · exact absurd ⟨b, hb.1, ha.1⟩ hfree
    · rfl
  have := (Finset.card_le_card hsubW).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hP_le _))
  omega

/-- Top mid-gap elimination for `(7, 13)` on `[0, 143]`: every admissible set `A ⊆ [0, 143]`
with `143 ∈ A` satisfies `hasNatDiff A 53`. -/
private lemma sporadic_7_13_hasDiff_53 {A : Finset ℕ} (hA : IsUniformPrimeSet 7 13 143 A)
    (_h143 : 143 ∈ A) : hasNatDiff A 53 := by
  rcases hA with ⟨hbound, _, hcard, hmod7, hmod13⟩
  by_contra hnf53
  let g₃ : ℕ → Finset ℕ := fun r => A ∩ ({r, r + 53, r + 106} : Finset ℕ)
  let g₂ : ℕ → Finset ℕ := fun r => A ∩ ({r, r + 53} : Finset ℕ)
  have hd3 : Set.PairwiseDisjoint (Finset.range 38 : Set ℕ) g₃ := fun x hx y hy hne => by
    rw [Finset.mem_coe, Finset.mem_range] at hx hy
    refine Finset.disjoint_left.2 (fun z a b => ?_)
    simp only [g₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at a b
    have a2 := a.2; have b2 := b.2; clear * - hx hy hne a2 b2; omega
  have hd2 : Set.PairwiseDisjoint (iccNat 38 52 : Set ℕ) g₂ := fun x hx y hy hne => by
    rw [Finset.mem_coe, mem_iccNat] at hx hy
    refine Finset.disjoint_left.2 (fun z a b => ?_)
    simp only [g₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at a b
    have a2 := a.2; have b2 := b.2; clear * - hx hy hne a2 b2; omega
  have hd32 : Disjoint ((Finset.range 38).biUnion g₃) ((iccNat 38 52).biUnion g₂) :=
    Finset.disjoint_left.2 (fun z a b => by
      rcases Finset.mem_biUnion.1 a with ⟨x, hx, hzx⟩
      rcases Finset.mem_biUnion.1 b with ⟨y, hy, hzy⟩
      rw [Finset.mem_range] at hx; rw [mem_iccNat] at hy
      simp only [g₃, g₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hzx hzy
      have a2 := hzx.2; have b2 := hzy.2; clear * - hx hy a2 b2; omega)
  have hcov : A = (Finset.range 38).biUnion g₃ ∪ (iccNat 38 52).biUnion g₂ := by
    ext z
    simp only [g₃, g₂, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, mem_iccNat,
      Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hz => ?_, fun h => h.elim (fun ⟨_, _, hz, _⟩ => hz) (fun ⟨_, _, hz, _⟩ => hz)⟩
    have hzb := hbound z hz
    have hd53 := Nat.div_add_mod z 53
    have hm53 : z % 53 < 53 := Nat.mod_lt z (leRfl rfl)
    by_cases hlt : z % 53 < 38
    · refine Or.inl ⟨z % 53, hlt, hz, ?_⟩
      generalize z / 53 = qz at hd53; generalize z % 53 = rz at hd53 hlt ⊢
      clear * - hzb hd53 hlt; omega
    · refine Or.inr ⟨z % 53, by clear * - hlt; omega, hz, ?_⟩
      generalize z / 53 = qz at hd53; generalize z % 53 = rz at hd53 hm53 hlt ⊢
      clear * - hzb hd53 hm53 hlt; omega
  have hle3 : ∀ r ∈ Finset.range 38, (g₃ r).card ≤ 2 :=
    fun r _ => (three_chain_le_two (leRfl rfl) hnf53 r).1
  have hle2 : ∀ r ∈ iccNat 38 52, (g₂ r).card ≤ 1 := fun r _ =>
    Finset.card_le_one.2 (fun a ha b hb => by
      simp only [g₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · rfl
      · exact absurd ⟨a, ha.1, hb.1⟩ hnf53
      · exact absurd ⟨b, hb.1, ha.1⟩ hnf53
      · rfl)
  have hsum2 : (∑ r ∈ iccNat 38 52, (g₂ r).card) ≤ 15 :=
    (Finset.sum_le_sum hle2).trans (by rw [Finset.sum_const, card_iccNat]; rfl)
  have htot : (∑ r ∈ Finset.range 38, (g₃ r).card) + (∑ r ∈ iccNat 38 52, (g₂ r).card) = 91 := by
    rw [← Finset.card_biUnion hd3, ← Finset.card_biUnion hd2,
      ← Finset.card_union_of_disjoint hd32, ← hcov, hcard]
  have heq3 : ∀ r ∈ Finset.range 38, (g₃ r).card = 2 :=
    finset_sum_eq_of_le hle3 (by
      have hsum2 : (∑ r ∈ iccNat 38 52, (g₂ r).card) ≤ 15 :=
        (Finset.sum_le_sum hle2).trans (by rw [Finset.sum_const, card_iccNat]; rfl)
      have hc : (∑ _ ∈ Finset.range 38, 2) = 76 := by
        rw [Finset.sum_const, Finset.card_range]; rfl
      have hsum3 : (∑ r ∈ Finset.range 38, (g₃ r).card) ≤ 76 :=
        (Finset.sum_le_sum hle3).trans (le_of_eq hc)
      rw [hc]; clear * - htot hsum2 hsum3; omega)
  have heq2 : ∀ r ∈ iccNat 38 52, (g₂ r).card = 1 :=
    finset_sum_eq_of_le hle2
      (by
        have hsum3 : (∑ r ∈ Finset.range 38, (g₃ r).card) ≤ 76 :=
          (Finset.sum_le_sum hle3).trans (by rw [Finset.sum_const, Finset.card_range]; rfl)
        rw [Finset.sum_const, card_iccNat]; change _ = 15; clear * - htot hsum2 hsum3; omega)
  have hends : ∀ r < 38, r ∈ A ∧ r + 53 ∉ A ∧ r + 106 ∈ A :=
    fun r hr => (three_chain_le_two (leRfl rfl) hnf53 r).2 (heq3 r (Finset.mem_range.2 hr))
  have hpair : ∀ r : ℕ, 38 ≤ r → r ≤ 52 → (r ∈ A ↔ r + 53 ∉ A) := by
    intro r hr1 hr2
    refine ⟨fun h1 h2 => hnf53 ⟨r, h1, h2⟩, fun h2 => ?_⟩
    rcases Finset.card_eq_one.1 (heq2 r (mem_iccNat.2 ⟨hr1, hr2⟩)) with ⟨w, hw⟩
    have hwm : w ∈ g₂ r := hw ▸ Finset.mem_singleton_self w
    simp only [g₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hwm
    rcases hwm.2 with rfl | rfl
    · exact hwm.1
    · exact absurd hwm.1 h2
  have hmod13_mid : ∀ j < 13,
      ((iccNat 38 52 ∪ iccNat 91 105).filter (fun x => x % 13 = j ∧ x ∈ A)).card =
        if j = 1 ∨ j = 12 then 2 else 1 := by
    intro j hj
    let base := (iccNat 0 37 ∪ iccNat 106 143).filter (fun x => x % 13 = j)
    let mid := (iccNat 38 52 ∪ iccNat 91 105).filter (fun x => x % 13 = j ∧ x ∈ A)
    have hpart : A.filter (fun x => x % 13 = j) = base ∪ mid := by
      ext x
      simp only [base, mid, Finset.mem_filter, Finset.mem_union, mem_iccNat]
      constructor
      · rintro ⟨hxA, hxm⟩
        have hxb := hbound x hxA
        by_cases h1 : x ≤ 37
        · exact Or.inl ⟨Or.inl ⟨Nat.zero_le _, h1⟩, hxm⟩
        · by_cases h2 : 106 ≤ x
          · exact Or.inl ⟨Or.inr ⟨h2, hxb⟩, hxm⟩
          · by_cases h3 : x ≤ 52
            · exact Or.inr ⟨Or.inl ⟨by clear * - h1; omega, h3⟩, hxm, hxA⟩
            · by_cases h4 : 91 ≤ x
              · exact Or.inr ⟨Or.inr ⟨h4, by clear * - h2; omega⟩, hxm, hxA⟩
              · exfalso
                apply (hends (x - 53) (by clear * - h4; omega)).2.1
                rwa [Nat.sub_add_cancel (by clear * - h3; omega)]
      · rintro (⟨h1 | h2, hxm⟩ | ⟨_, hxm, hxA⟩)
        · exact ⟨(hends x (Nat.lt_succ_of_le h1.2)).1, hxm⟩
        · refine ⟨?_, hxm⟩
          have := (hends (x - 106) (by clear * - h2; omega)).2.2
          rwa [Nat.sub_add_cancel h2.1] at this
        · exact ⟨hxA, hxm⟩
    have hdisj : Disjoint base mid := Finset.disjoint_left.2 (fun x a b => by
      simp only [base, mid, Finset.mem_filter, Finset.mem_union, mem_iccNat] at a b
      have a1 := a.1; have b1 := b.1; clear * - a1 b1; omega)
    have hcb : base.card = if j = 1 ∨ j = 12 then 5 else 6 := by
      simp only [base, Finset.filter_union]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_left.2 (fun _ a b =>
          Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 a).2 (leRfl rfl)) (mem_iccNat.1 b).1))),
        card_filter_mod_icc 0 38 13 j (leRfl rfl) (leRfl rfl) hj,
        card_filter_mod_icc 106 38 13 j (leRfl rfl) (leRfl rfl) hj]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
          j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by clear * - hj; omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have htot' : base.card + mid.card = 7 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hmod13 j hj]
    rw [hcb] at htot'; dsimp only [mid] at htot'
    by_cases h1 : j = 1
    · subst h1; simp only [true_or, ↓reduceIte] at htot' ⊢; exact Nat.add_left_cancel htot'
    · by_cases h12 : j = 12
      · subst h12; simp only [or_true, ↓reduceIte] at htot' ⊢; exact Nat.add_left_cancel htot'
      · simp only [h1, h12, or_self, ↓reduceIte] at htot' ⊢; exact Nat.add_left_cancel htot'
  let ind : ℕ → ℕ := fun x => if x ∈ A then 1 else 0
  have hind2 : ∀ a b : ℕ, a ≠ b →
      (({a, b} : Finset ℕ).filter (fun x => x ∈ A)).card = ind a + ind b := fun a b hne => by
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ind, ha, hb, hne]
  have hind3 : ∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c →
      (({a, b, c} : Finset ℕ).filter (fun x => x ∈ A)).card = ind a + ind b + ind c :=
    fun a b c h1 h2 h3 => by
      rw [Finset.filter_insert]
      by_cases ha : a ∈ A
      · rw [if_pos ha, Finset.card_insert_of_notMem (by simp [h1, h2]), hind2 b c h3]
        simp only [ind, ha, ↓reduceIte]; omega
      · rw [if_neg ha, hind2 b c h3]; simp only [ind, ha, ↓reduceIte]; omega
  have hmid_sub : ∀ j : ℕ, ∀ S : Finset ℕ,
      (∀ x : ℕ, ((38 ≤ x ∧ x ≤ 52) ∨ (91 ≤ x ∧ x ≤ 105)) ∧ x % 13 = j ↔ x ∈ S) →
      ((iccNat 38 52 ∪ iccNat 91 105).filter (fun x => x % 13 = j ∧ x ∈ A)) =
        S.filter (fun x => x ∈ A) := fun j S hiff => by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, mem_iccNat, ← and_assoc, hiff x]
  have hp_ind : ∀ r : ℕ, 38 ≤ r → r ≤ 52 → ind r + ind (r + 53) = 1 := fun r h1 h2 => by
    have := hpair r h1 h2
    by_cases ha : r ∈ A <;> by_cases hb : r + 53 ∈ A <;> simp [ind, ha, hb] at this ⊢
  have e1 : ind 40 + ind 92 + ind 105 = 2 := by
    have h := hmod13_mid 1 (leRfl rfl)
    rw [hmid_sub 1 {40, 92, 105} (fun x => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; clear * -; omega),
      hind3 40 92 105 nofun nofun nofun] at h
    simpa using h
  have hstep : ∀ k : ℕ, 40 ≤ k → k ≤ 49 → ind k = ind (k + 1) := fun k h1 h2 => by
    have a := hp_ind k (by clear * - h1; omega) (by clear * - h2; omega)
    have h := hmod13_mid (k - 38) (by clear * - h2; omega)
    rw [hmid_sub (k - 38) {k + 1, k + 53} (fun x => by
        simp only [Finset.mem_insert, Finset.mem_singleton]; clear * - h1 h2; omega),
      hind2 (k + 1) (k + 53) (by clear * -; omega), if_neg (by clear * - h1 h2; omega)] at h
    exact Nat.add_right_cancel (a.trans h.symm)
  have hchain : ∀ k d : ℕ, 40 ≤ k → k + d ≤ 50 → ind k = ind (k + d) := by
    intro k d h1
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro h2
      exact (ih (by clear * - h2; omega)).trans
        (hstep (k + d) (by clear * - h1; omega) (by clear * - h2; omega))
  have htwo : (43 ∈ A ∧ 50 ∈ A) ∨ (92 ∈ A ∧ 99 ∈ A) := by
    by_cases h43 : 43 ∈ A
    · have h50 : ind 50 = 1 := (hchain 43 7 (leRfl rfl) (leRfl rfl)).symm.trans (if_pos h43)
      exact Or.inl ⟨h43, by by_contra c; simp [ind, c] at h50⟩
    · have h43_0 : ind 43 = 0 := if_neg h43
      have h40 : ind 40 = 0 := (hchain 40 3 (leRfl rfl) (leRfl rfl)).trans h43_0
      have h46 : ind 46 = 0 := (hchain 43 3 (leRfl rfl) (leRfl rfl)).symm.trans h43_0
      have h99 : ind 99 = 1 := by
        have e := hp_ind 46 (leRfl rfl) (leRfl rfl); rw [h46, zero_add] at e; exact e
      have h105 : ind 105 ≤ 1 := by dsimp only [ind]; split_ifs <;> exact leRfl rfl
      have h92 : ind 92 = 1 := by
        rw [h40, zero_add] at e1
        have : ind 92 ≤ 1 := by dsimp only [ind]; split_ifs <;> exact leRfl rfl
        clear * - e1 this h105; omega
      exact Or.inr ⟨by by_contra c; simp [ind, c] at h92, by by_contra c; simp [ind, c] at h99⟩
  let base7 := (iccNat 0 37 ∪ iccNat 106 143).filter (fun x => x % 7 = 1)
  have hbase7_sub : base7 ⊆ A.filter (fun x => x % 7 = 1) := fun x hx => by
    rcases Finset.mem_filter.1 hx with ⟨hxu, hxm⟩
    refine Finset.mem_filter.2 ⟨?_, hxm⟩
    rcases Finset.mem_union.1 hxu with h1 | h2
    · exact (hends x (Nat.lt_succ_of_le (mem_iccNat.1 h1).2)).1
    · rw [mem_iccNat] at h2
      have := (hends (x - 106) (by clear * - h2; omega)).2.2
      rwa [Nat.sub_add_cancel h2.1] at this
  have hbase7_card : base7.card = 12 := by
    simp only [base7, Finset.filter_union]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.disjoint_left.2 (fun _ a b =>
          Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 a).2 (leRfl rfl)) (mem_iccNat.1 b).1))),
      card_filter_mod_icc 0 38 7 1 (leRfl rfl) (leRfl rfl) (leRfl rfl),
      card_filter_mod_icc 106 38 7 1 (leRfl rfl) (leRfl rfl) (leRfl rfl)]; rfl
  have hkill : ∀ u v : ℕ, 38 ≤ u → u < v → v ≤ 105 → u % 7 = 1 → v % 7 = 1 →
      u ∈ A → v ∈ A → False := fun u v h1 h2 h3 hm1 hm2 hu hv => by
    have hsub : base7 ∪ ({u, v} : Finset ℕ) ⊆ A.filter (fun x => x % 7 = 1) := fun x hx => by
      rcases Finset.mem_union.1 hx with hb | hp'
      · exact hbase7_sub hb
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
        rcases hp' with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hu, hm1⟩
        · exact Finset.mem_filter.2 ⟨hv, hm2⟩
    have hd : Disjoint base7 ({u, v} : Finset ℕ) := Finset.disjoint_left.2 (fun x a b => by
      simp only [base7, Finset.mem_filter, Finset.mem_union, mem_iccNat,
        Finset.mem_insert, Finset.mem_singleton] at a b
      have a1 := a.1; clear * - h1 h2 h3 a1 b; omega)
    have hc := Finset.card_le_card hsub
    rw [hmod7 1 (leRfl rfl), Finset.card_union_of_disjoint hd, hbase7_card,
      Finset.card_insert_of_notMem (fun h => Nat.ne_of_lt h2 (Finset.mem_singleton.1 h)),
      Finset.card_singleton] at hc
    exact absurd hc nofun
  rcases htwo with ⟨h43, h50⟩ | ⟨h92, h99⟩
  · exact hkill 43 50 (leRfl rfl) (leRfl rfl) (leRfl rfl) rfl rfl h43 h50
  · exact hkill 92 99 (leRfl rfl) (leRfl rfl) (leRfl rfl) rfl rfl h92 h99

/-- Sharp lower bound `N(7, 13) ≥ 143`: every admissible `A ⊆ [0, 143]` for `(7, 13)` has a
natural-number unique-overlap witness. -/
private lemma sporadic_7_13_lower {A : Finset ℕ} (hA : IsUniformPrimeSet 7 13 143 A) :
    HasUniqueNatOverlapPoint A := by
  have hp7 : Nat.Prime 7 := Nat.prime_def_lt'.2 ⟨leRfl rfl, fun m hm1 hm2 hd => by
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by clear * - hm1 hm2; omega) with
      rfl | rfl | rfl | rfl | rfl <;> exact absurd h0 nofun⟩
  have hq13 : Nat.Prime 13 := Nat.prime_def_lt'.2 ⟨leRfl rfl, fun m hm1 hm2 hd => by
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
        m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 by clear * - hm1 hm2; omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h0 nofun⟩
  by_cases h143 : 143 ∈ A
  · by_contra hno
    have hnot53 : hasNatDiff A 53 := sporadic_7_13_hasDiff_53 hA h143
    rcases hA with ⟨hbound, h0, hcard, hmod7, hmod13⟩
    rcases least_missing_natDiff hbound h0 hno with ⟨d₁, hd1, h2d1, hfree1, hmin1⟩
    have hgap : ∀ u : ℕ, 1 ≤ u → u ≤ 143 → ¬ hasNatDiff A u →
        (46 ≤ u ∧ u ≤ 53) ∨ 91 ≤ u := by
      intro u hu1 _ hnfu
      have hbd := card_le_of_not_hasNatDiff hu1 hnfu 144
        (fun a ha => Nat.lt_succ_of_le (hbound a ha))
      dsimp only at hbd; rw [hcard] at hbd
      let m := 144 / (2 * u)
      have hb1 : 91 ≤ 144 - m * u := (Nat.le_min.1 hbd).1
      have hb2 : 91 ≤ (m + 1) * u := (Nat.le_min.1 hbd).2
      clear_value m; clear * - hb1 hb2
      rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
      · exfalso
        have hmu : 2 * u ≤ m * u := Nat.mul_le_mul_right u hm2
        rw [Nat.add_mul, one_mul] at hb2; omega
    have hd1_b : 46 ≤ d₁ ∧ d₁ ≤ 52 := by
      rcases hgap d₁ hd1 (by clear * - h2d1; omega) hfree1 with ⟨h1, h2⟩ | hge
      · have hne : d₁ ≠ 53 := fun e => hfree1 (e ▸ hnot53); exact ⟨h1, by clear * - h2 hne; omega⟩
      · clear * - h2d1 hge; omega
    let G₁ := (iccNat 46 52).filter (fun u => ¬ hasNatDiff A u)
    have hd1_G1 : d₁ ∈ G₁ := Finset.mem_filter.2 ⟨mem_iccNat.2 hd1_b, hfree1⟩
    let d₂ := G₁.max' ⟨d₁, hd1_G1⟩
    have hd2_f := Finset.mem_filter.1 (Finset.max'_mem G₁ ⟨d₁, hd1_G1⟩)
    have hd2_b : d₁ ≤ d₂ ∧ d₂ ≤ 52 ∧ ¬ hasNatDiff A d₂ :=
      ⟨Finset.le_max' G₁ d₁ hd1_G1, (mem_iccNat.1 hd2_f.1).2, hd2_f.2⟩
    have hd2_max : ∀ u ∈ G₁, u ≤ d₂ := fun u hu => Finset.le_max' G₁ u hu
    clear_value d₂; clear hd1_G1 hd2_f
    set kmin := 38 + 2 * d₁
    have hkmin_eq : kmin = 38 + 2 * d₁ := rfl
    clear_value kmin
    have honly : ∀ u : ℕ, 1 ≤ u → u < kmin → ¬ hasNatDiff A u → d₁ ≤ u ∧ u ≤ d₂ := by
      intro u hu1 hult hnfu
      have hu143 : u ≤ 143 := by clear * - hult hkmin_eq hd1_b; omega
      rcases hgap u hu1 hu143 hnfu with ⟨h1, h2⟩ | hge
      · have hu52 : u ≤ 52 := by
          have hne : u ≠ 53 := fun e => hnfu (e ▸ hnot53); clear * - h2 hne; omega
        exact ⟨by by_contra hlt; exact hnfu (hmin1 u hu1 (Nat.lt_of_not_ge hlt)),
          hd2_max u (Finset.mem_filter.2 ⟨mem_iccNat.2 ⟨h1, hu52⟩, hnfu⟩)⟩
      · exfalso
        have hfl := large_gap_floor hbound hd1 (by clear * - hd1_b; omega)
          (by clear * - hd1_b; omega) hfree1 (by rw [hcard]; exact hge) hu143
          (by rw [hcard]; clear * - hd1_b; omega) hnfu
        rw [hcard] at hfl; clear * - hfl hult hkmin_eq; omega
    have hd2_le51 : d₂ ≤ 51 := by
      by_contra h52'
      have hd2_52 : d₂ = 52 := by clear * - h52' hd2_b; omega
      have hnf52 : ¬ hasNatDiff A 52 := hd2_52 ▸ hd2_b.2.2
      have hfix12 : ∀ r : ℕ, 1 ≤ r → r ≤ 12 →
          r ∈ A ∧ r + 13 ∈ A ∧ r + 26 ∈ A ∧ r + 52 ∉ A ∧ r + 65 ∉ A ∧ r + 78 ∉ A ∧
          r + 104 ∈ A ∧ r + 117 ∈ A ∧ r + 130 ∈ A ∧ (r + 39 ∈ A ∨ r + 91 ∈ A) := by
        intro r hr1 hr2
        let C₀ := A ∩ ({r, r + 52, r + 104} : Finset ℕ)
        let C₁ := A ∩ ({r + 13, r + 65, r + 117} : Finset ℕ)
        let C₂ := A ∩ ({r + 26, r + 78, r + 130} : Finset ℕ)
        let C₃ := A ∩ ({r + 39, r + 91} : Finset ℕ)
        have hsub : A.filter (fun x => x % 13 = r) ⊆ C₀ ∪ C₁ ∪ C₂ ∪ C₃ := fun x hx => by
          rcases Finset.mem_filter.1 hx with ⟨hxA, hxm⟩
          have hxb := hbound x hxA
          simp only [C₀, C₁, C₂, C₃, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton, hxA, true_and]; clear * - hxb hxm hr1 hr2; omega
        have t0 := three_chain_le_two (leRfl rfl) hnf52 r
        have t1 := three_chain_le_two (leRfl rfl) hnf52 (r + 13)
        have t2 := three_chain_le_two (leRfl rfl) hnf52 (r + 26)
        have c3 : C₃.card ≤ 1 := Finset.card_le_one.2 (fun a ha b hb => by
          simp only [C₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha.2 with ea | ea <;> rcases hb.2 with eb | eb
          · exact ea.trans eb.symm
          · exact absurd ⟨r + 39, ea ▸ ha.1,
              by rw [Nat.add_assoc r 39 52]; exact eb ▸ hb.1⟩ hnf52
          · exact absurd ⟨r + 39, eb ▸ hb.1,
              by rw [Nat.add_assoc r 39 52]; exact ea ▸ ha.1⟩ hnf52
          · exact ea.trans eb.symm)
        simp only [Nat.add_assoc r 13 52, Nat.add_assoc r 13 104,
          Nat.add_assoc r 26 52, Nat.add_assoc r 26 104] at t1 t2
        have h7 : 7 ≤ C₀.card + C₁.card + C₂.card + C₃.card := by
          rw [← hmod13 r (Nat.lt_succ_of_le hr2)]
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
        have c0 : C₀.card ≤ 2 := t0.1
        have c1 : C₁.card ≤ 2 := t1.1
        have c2 : C₂.card ≤ 2 := t2.1
        have hc012 : C₀.card = 2 ∧ C₁.card = 2 ∧ C₂.card = 2 ∧ 0 < C₃.card := by
          clear * - h7 c0 c1 c2 c3; omega
        have r0 := t0.2 hc012.1; have r1 := t1.2 hc012.2.1; have r2 := t2.2 hc012.2.2.1
        rcases Finset.card_pos.1 hc012.2.2.2 with ⟨w, hw⟩
        simp only [C₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
        exact ⟨r0.1, r1.1, r2.1, r0.2.1, r1.2.1, r2.2.1, r0.2.2, r1.2.2, r2.2.2,
          hw.2.elim (fun h => Or.inl (h ▸ hw.1)) (fun h => Or.inr (h ▸ hw.1))⟩
      by_cases hd1_52 : d₁ = 52
      · have hdisj := singleton_mid_gap_disjoint hbound h0 hno hd1 hfree1
          (fun u h1 h2 hnf => by
            have hu := honly u h1 h2 hnf; clear * - hu hd1_52 hd2_52; omega)
          (by clear * - hd1_52 hkmin_eq; omega) (by clear * - hd1_52 hkmin_eq; omega)
        rcases (hfix12 1 le_rfl (leRfl rfl)).2.2.2.2.2.2.2.2.2 with h40 | h92
        · exact hdisj 40 h40 (by rw [hd1_52]) (by rw [hd1_52]; exact leRfl rfl)
        · exact hdisj 92 h92 (by rw [hd1_52]; exact leRfl rfl) (by rw [hd1_52]; exact leRfl rfl)
      · have hzero66 : ∀ w : ℕ, 66 ≤ w → w ≤ 77 → w ∉ A := by
          intro w hw1 hw2
          have := (hfix12 (w - 65) (by clear * - hw1; omega) (by clear * - hw2; omega)).2.2.2.2.1
          rwa [Nat.sub_add_cancel (le_trans (leRfl rfl) hw1)] at this
        by_cases hd1_46 : d₁ = 46
        · have hsub46 : A ⊆ iccNat 0 45 ∪ iccNat 98 143 := by
            intro z hz
            have hzb := hbound z hz
            rw [Finset.mem_union, mem_iccNat, mem_iccNat]
            by_cases hok : z ≤ 45 ∨ 98 ≤ z
            · clear * - hzb hok; omega
            · exfalso
              by_cases hmod0 : z % 13 = 0
              · have hc : z = 52 ∨ z = 65 ∨ z = 78 ∨ z = 91 := by clear * - hzb hok hmod0; omega
                rcases hc with rfl | rfl | rfl | rfl
                · exact hnf52 ⟨0, h0, hz⟩
                · exact hfree1 ⟨65, hz,
                    by rw [hd1_46]; exact (hfix12 7 (leRfl rfl) (leRfl rfl)).2.2.2.2.2.2.1⟩
                · exact hfree1 ⟨32, (hfix12 6 (leRfl rfl) (leRfl rfl)).2.2.1, by rwa [hd1_46]⟩
                · exact hnf52 ⟨91, hz, h143⟩
              · let r := z % 13
                have hr_b : 1 ≤ r ∧ r ≤ 12 := by clear * - hmod0; omega
                have hf := hfix12 r hr_b.1 hr_b.2
                have hc : z = r + 39 ∨ z = r + 52 ∨ z = r + 65 ∨
                    z = r + 78 ∨ z = r + 91 := by clear * - hzb hok hr_b; omega
                clear_value r
                rcases hc with he | he | he | he | he
                · by_cases hr7 : r = 7
                  · exact hfree1 ⟨0, h0, by
                      rwa [hd1_46, show (0 + 46 : ℕ) = z by clear * - he hr7; omega]⟩
                  · have hrm : r - 7 ∈ A := (hfix12 (r - 7) (by clear * - he hok hr7; omega)
                      (by clear * - hr_b; omega)).1
                    exact hfree1 ⟨r - 7, hrm,
                      by rwa [hd1_46, show r - 7 + 46 = z by clear * - he hok hr7; omega]⟩
                · exact hf.2.2.2.1 (he ▸ hz)
                · exact hf.2.2.2.2.1 (he ▸ hz)
                · exact hf.2.2.2.2.2.1 (he ▸ hz)
                · by_cases hr6 : r = 6
                  · exact hfree1 ⟨97, by rwa [show (97 : ℕ) = z by clear * - he hr6; omega],
                      by rw [hd1_46]; exact h143⟩
                  · have hr7 : r + 7 + 130 ∈ A :=
                      (hfix12 (r + 7) (Nat.le_add_left _ _)
                        (by clear * - he hok hr6; omega)).2.2.2.2.2.2.2.2.1
                    exact hfree1 ⟨z, hz,
                      by rwa [hd1_46, show z + 46 = r + 7 + 130 by clear * - he; omega]⟩
          have hc4 := Finset.card_le_card (Finset.filter_subset_filter (fun x => x % 7 = 4) hsub46)
          rw [hmod7 4 (leRfl rfl), Finset.filter_union] at hc4
          have hle12 : ((iccNat 0 45).filter (fun x => x % 7 = 4)).card +
              ((iccNat 98 143).filter (fun x => x % 7 = 4)).card = 12 := by
            rw [card_filter_mod_icc 0 46 7 4 (leRfl rfl) (leRfl rfl) (leRfl rfl),
              card_filter_mod_icc 98 46 7 4 (leRfl rfl) (leRfl rfl) (leRfl rfl)]; rfl
          exact absurd (hc4.trans ((Finset.card_union_le _ _).trans (le_of_eq hle12))) nofun
        · have hmid := zero_interval_forbids_middle (z₀ := 66) hbound h0 hno hd1
            (by clear * - hd1_b hd1_52 hd2_52; omega) hd2_b.2.2 honly
            (by clear * - hd2_52; omega) (by clear * - hd1_b hd2_52 hkmin_eq; omega)
            (by clear * - hd1_b hd2_52 hkmin_eq; omega)
            (fun w h1 h2 => hzero66 w h1 (by clear * - h2 hd1_b hd1_46 hd2_52; omega))
          have hsub90 : A ⊆ iccNat 0 44 ∪ iccNat 99 143 := fun z hz => by
            have hzb := hbound z hz
            by_cases h1 : z ≤ 44
            · exact Finset.mem_union_left _ (mem_iccNat.2 ⟨Nat.zero_le _, h1⟩)
            · by_cases h2 : 99 ≤ z
              · exact Finset.mem_union_right _ (mem_iccNat.2 ⟨h2, hzb⟩)
              · exact False.elim (hmid z hz (by clear * - h1 hd1_b hd1_46 hd2_52; omega)
                  (by clear * - h2 hd1_b hd1_46 hd2_52; omega))
          have hc90 := (Finset.card_le_card hsub90).trans ((Finset.card_union_le _ _).trans
            (by rw [card_iccNat, card_iccNat]))
          rw [hcard] at hc90; exact absurd hc90 nofun
    have hmid_empty : ∀ z ∈ A, 144 ≤ z + d₁ + d₂ → z < d₁ + d₂ → False := by
      by_cases h12 : d₁ = d₂
      · intro z hz ha hb
        exact singleton_mid_gap_disjoint hbound h0 hno hd1 hfree1
          (fun u h1 h2 hnf => by have hu := honly u h1 h2 hnf; clear * - hu h12; omega)
          (by clear * - hkmin_eq; omega) (by clear * - hd1_b hkmin_eq; omega)
          z hz (by clear * - ha h12; omega) (by clear * - hb h12; omega)
      · set a₁ := 52 - d₁
        have ha₁_eq : a₁ + d₁ = 52 ∧ 2 ≤ a₁ ∧ a₁ ≤ 6 := by
          clear * - hd1_b hd2_b hd2_le51 h12; omega
        clear_value a₁
        let W := (Finset.range 144).filter (fun v => v % 13 < a₁ ∨ 13 - a₁ ≤ v % 13)
        let S := ((iccNat 8 10 ×ˢ Finset.range a₁).image (fun kt => kt.1 * 13 + kt.2)) ∪
          ((iccNat 0 2 ×ˢ Finset.range a₁).image (fun kt => kt.1 * 13 + (13 - a₁ + kt.2))) ∪
          (if a₁ = 0 then ∅ else {143})
        let P := (iccNat 0 7 ×ˢ Finset.range a₁).image (fun kt => kt.1 * 13 + kt.2)
        have hWcard : (A ∩ W).card = 14 * a₁ :=
          card_inter_extreme_mod (p := 7) (q := 13) (N := 143)
            (by clear * - ha₁_eq; omega) hbound hmod13
        have ha_ne : a₁ ≠ 0 := by clear * - ha₁_eq; omega
        have hScard : S.card = 6 * a₁ + 1 := by
          simp only [S, ha_ne, ↓reduceIte]
          let U₁ := (iccNat 8 10 ×ˢ Finset.range a₁).image (fun kt => kt.1 * 13 + kt.2)
          let U₂ := (iccNat 0 2 ×ˢ Finset.range a₁).image
            (fun kt => kt.1 * 13 + (13 - a₁ + kt.2))
          have hd12' : Disjoint U₁ U₂ := Finset.disjoint_left.2 (fun x a b => by
            rcases Finset.mem_image.1 a with ⟨⟨k₁, t₁⟩, h₁, rfl⟩
            rcases Finset.mem_image.1 b with ⟨⟨k₂, t₂⟩, h₂, heq⟩
            have c1 := mem_iccNat.1 (Finset.mem_product.1 h₁).1
            have c2 := mem_iccNat.1 (Finset.mem_product.1 h₂).1
            have c3 := Finset.mem_range.1 (Finset.mem_product.1 h₁).2
            have c4 := Finset.mem_range.1 (Finset.mem_product.1 h₂).2
            clear * - c1 c2 c3 c4 ha₁_eq heq; omega)
          have hd3' : Disjoint (U₁ ∪ U₂) {143} := Finset.disjoint_singleton_right.2 (fun h => by
            rcases Finset.mem_union.1 h with a | b
            · rcases Finset.mem_image.1 a with ⟨⟨k, t⟩, hk, heq⟩
              have c1 := mem_iccNat.1 (Finset.mem_product.1 hk).1
              have c2 := Finset.mem_range.1 (Finset.mem_product.1 hk).2
              clear * - c1 c2 ha₁_eq heq; omega
            · rcases Finset.mem_image.1 b with ⟨⟨k, t⟩, hk, heq⟩
              have c1 := mem_iccNat.1 (Finset.mem_product.1 hk).1
              have c2 := Finset.mem_range.1 (Finset.mem_product.1 hk).2
              clear * - c1 c2 ha₁_eq heq; omega)
          rw [Finset.card_union_of_disjoint hd3', Finset.card_union_of_disjoint hd12',
            Finset.card_singleton,
            Finset.card_image_of_injOn (fun ⟨k₁, t₁⟩ h₁ ⟨k₂, t₂⟩ h₂ h => by
              have r1 : t₁ < 13 := lt_trans (Finset.mem_range.1 (Finset.mem_product.1 h₁).2)
                (lt_of_le_of_lt ha₁_eq.2.2 (leRfl rfl))
              have r2 : t₂ < 13 := lt_trans (Finset.mem_range.1 (Finset.mem_product.1 h₂).2)
                (lt_of_le_of_lt ha₁_eq.2.2 (leRfl rfl))
              rcases q_r_eq r1 r2 h with ⟨ek, er⟩; exact Prod.ext ek er),
            Finset.card_image_of_injOn (fun ⟨k₁, t₁⟩ h₁ ⟨k₂, t₂⟩ h₂ h => by
              have r1 : 13 - a₁ + t₁ < 13 := by
                have c := Finset.mem_range.1 (Finset.mem_product.1 h₁).2; clear * - c ha₁_eq; omega
              have r2 : 13 - a₁ + t₂ < 13 := by
                have c := Finset.mem_range.1 (Finset.mem_product.1 h₂).2; clear * - c ha₁_eq; omega
              rcases q_r_eq r1 r2 h with ⟨ek, er⟩
              exact Prod.ext ek (Nat.add_left_cancel er)),
            Finset.card_product, Finset.card_product, card_iccNat, card_iccNat,
            Finset.card_range]; clear * -; omega
        have hPcard : P.card = 8 * a₁ := by
          rw [Finset.card_image_of_injOn (fun ⟨k₁, t₁⟩ h₁ ⟨k₂, t₂⟩ h₂ h => by
            have a13 : a₁ ≤ 13 := le_trans ha₁_eq.2.2 (leRfl rfl)
            rcases q_r_eq (lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 h₁).2) a13)
              (lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 h₂).2) a13) h with ⟨ek, er⟩
            exact Prod.ext ek er), Finset.card_product, card_iccNat,
            Finset.card_range]
        have hcov : ∀ w ∈ W, w ∈ S ∨ ∃ u ∈ P, w = u ∨ w = u + d₁ := by
          intro w hw
          rcases Finset.mem_filter.1 hw with ⟨hw144, hwr⟩
          rw [Finset.mem_range] at hw144
          set k := w / 13
          set r := w % 13
          have hwk : w = k * 13 + r ∧ r < 13 :=
            ⟨by have hd := Nat.div_add_mod w 13; rw [Nat.mul_comm] at hd; exact hd.symm,
             Nat.mod_lt w (leRfl rfl)⟩
          clear_value k r
          by_cases hw143 : w = 143
          · left; apply Finset.mem_union_right
            simp only [ha_ne, ↓reduceIte, Finset.mem_singleton, hw143]
          · rcases hwr with hra | hrqa
            · by_cases hk7 : k ≤ 7
              · right; exact ⟨w, Finset.mem_image.2 ⟨(k, r),
                  Finset.mem_product.2 ⟨mem_iccNat.2 ⟨Nat.zero_le _, hk7⟩, Finset.mem_range.2 hra⟩,
                  hwk.1.symm⟩, Or.inl rfl⟩
              · left; apply Finset.mem_union_left; apply Finset.mem_union_left
                exact Finset.mem_image.2 ⟨(k, r), Finset.mem_product.2
                  ⟨mem_iccNat.2 (by clear * - hk7 hwk hw144 hw143; omega),
                   Finset.mem_range.2 hra⟩, hwk.1.symm⟩
            · by_cases hk2 : k ≤ 2
              · left; apply Finset.mem_union_left; apply Finset.mem_union_right
                exact Finset.mem_image.2 ⟨(k, r - (13 - a₁)),
                  Finset.mem_product.2 ⟨mem_iccNat.2 ⟨Nat.zero_le _, hk2⟩,
                    Finset.mem_range.2 (by clear * - hrqa hwk ha₁_eq; omega)⟩,
                  by clear * - hrqa hwk; omega⟩
              · right; exact ⟨(k - 3) * 13 + (r - (13 - a₁)),
                  Finset.mem_image.2 ⟨(k - 3, r - (13 - a₁)),
                    Finset.mem_product.2 ⟨mem_iccNat.2
                      (by clear * - hk2 hwk hw144 hrqa ha₁_eq; omega),
                      Finset.mem_range.2 (by clear * - hrqa hwk ha₁_eq; omega)⟩, rfl⟩,
                  Or.inr (by clear * - hk2 hrqa hwk ha₁_eq; omega)⟩
        let B₁ := iccNat 117 (117 + a₁ - 1)
        let B₂ := iccNat (26 - a₁) 25
        have hB1 : B₁ ⊆ S := fun x hx => by
          rw [mem_iccNat] at hx
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨(9, x - 117),
              Finset.mem_product.2 ⟨mem_iccNat.2 ⟨leRfl rfl, leRfl rfl⟩,
                Finset.mem_range.2 (by clear * - hx; omega)⟩, by clear * - hx; omega⟩))
        have hB2 : B₂ ⊆ S := fun x hx => by
          rw [mem_iccNat] at hx
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(1, x - (26 - a₁)),
              Finset.mem_product.2 ⟨mem_iccNat.2 ⟨leRfl rfl, leRfl rfl⟩,
                Finset.mem_range.2 (by clear * - hx ha₁_eq; omega)⟩,
              by clear * - hx ha₁_eq; omega⟩))
        have hBd : Disjoint B₁ B₂ := Finset.disjoint_left.2 (fun _ a b =>
          Nat.not_le_of_gt (lt_of_le_of_lt (mem_iccNat.1 b).2 (leRfl rfl)) (mem_iccNat.1 a).1)
        rcases slack_one_two_blocks hfree1 hB1 hB2 hBd hcov
            (by clear * - hWcard hScard hPcard; omega) with h1A | h2A
        · have hz1 : d₁ < d₂ ∧ d₂ + 144 ≤ 117 - d₂ + (d₂ - d₁) + kmin ∧
              117 - d₂ + (d₂ - d₁) ≤ kmin - d₂ := by
            clear * - hd1_b hd2_b hd2_le51 h12 hkmin_eq; omega
          exact zero_interval_forbids_middle (z₀ := 117 - d₂) hbound h0 hno hd1 hz1.1
            hd2_b.2.2 honly (by clear * - hd2_le51; omega) hz1.2.1 hz1.2.2 (fun w hw1 hw2 hwA =>
              hd2_b.2.2 ⟨w, hwA, h1A (mem_iccNat.2 (by clear * - hw1 hw2 ha₁_eq hd2_le51; omega))⟩)
        · have hz2 : d₁ < d₂ ∧ d₂ + 144 ≤ 26 - a₁ + d₂ + (d₂ - d₁) + kmin ∧
              26 - a₁ + d₂ + (d₂ - d₁) ≤ kmin - d₂ := by
            clear * - hd1_b hd2_b hd2_le51 h12 ha₁_eq hkmin_eq; omega
          exact zero_interval_forbids_middle (z₀ := 26 - a₁ + d₂) hbound h0 hno hd1 hz2.1
            hd2_b.2.2 honly (Nat.le_add_left _ _) hz2.2.1 hz2.2.2 (fun w hw1 hw2 hwA =>
              hd2_b.2.2 ⟨w - d₂,
                h2A (mem_iccNat.2 (by clear * - hw1 hw2 ha₁_eq hd1_b hd2_le51; omega)),
                by rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_left _ _) hw1)]⟩)
    have hside : ∀ lo hi : ℕ, 143 ≤ lo + hi → hi ≤ d₁ + d₂ →
        ∀ z ∈ A, z ≤ lo ∨ hi ≤ z := fun lo hi h1 h2 z hz => by
      by_cases c1 : z ≤ lo; · exact Or.inl c1
      by_cases c2 : hi ≤ z; · exact Or.inr c2
      exact False.elim (hmid_empty z hz (by clear * - c1 h1 h2; omega)
        (lt_of_lt_of_le (Nat.lt_of_not_ge c2) h2))
    by_cases hsum99 : 99 ≤ d₁ + d₂
    · have hsub : A ⊆ iccNat 0 44 ∪ iccNat 99 143 := fun z hz =>
        (hside 44 99 (leRfl rfl) hsum99 z hz).elim
          (fun c1 => Finset.mem_union_left _ (mem_iccNat.2 ⟨Nat.zero_le _, c1⟩))
          (fun c2 => Finset.mem_union_right _ (mem_iccNat.2 ⟨c2, hbound z hz⟩))
      have hc90 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (by rw [card_iccNat, card_iccNat]))
      rw [hcard] at hc90; exact absurd hc90 nofun
    · have h46_47_48 : d₁ = 46 ∨ d₁ = 47 ∨ (d₁ = 48 ∧ d₂ = 48) ∨ (d₁ = 48 ∧ d₂ = 49) ∨
          (d₁ = 48 ∧ d₂ = 50) ∨ (d₁ = 49 ∧ d₂ = 49) := by
        clear * - hd1_b hd2_b hsum99; omega
      have hkill98 : (∀ z ∈ A, z ≤ 45 ∨ 98 ≤ z) → False := by
        intro hsub'
        have hsub : A ⊆ iccNat 0 45 ∪ iccNat 98 143 := fun z hz =>
          (hsub' z hz).elim (fun h => Finset.mem_union_left _ (mem_iccNat.2 ⟨Nat.zero_le _, h⟩))
            (fun h => Finset.mem_union_right _ (mem_iccNat.2 ⟨h, hbound z hz⟩))
        have hle12 : ((iccNat 0 45).filter (fun x => x % 7 = 4)).card +
            ((iccNat 98 143).filter (fun x => x % 7 = 4)).card = 12 := by
          rw [card_filter_mod_icc 0 46 7 4 (leRfl rfl) (leRfl rfl) (leRfl rfl),
            card_filter_mod_icc 98 46 7 4 (leRfl rfl) (leRfl rfl) (leRfl rfl)]; rfl
        have hc4 : (A.filter (fun x => x % 7 = 4)).card ≤ 12 :=
          (Finset.card_le_card (Finset.filter_subset_filter (fun x => x % 7 = 4) hsub)).trans
            (by rw [Finset.filter_union]; exact (Finset.card_union_le _ _).trans (le_of_eq hle12))
        rw [hmod7 4 (leRfl rfl)] at hc4; exact absurd hc4 nofun
      rcases h46_47_48 with rfl | rfl | ⟨rfl, hd2e⟩ | ⟨rfl, hd2e⟩ | ⟨rfl, hd2e⟩ | ⟨rfl, hd2e⟩
      · have hmid46 : ∀ z ∈ A, z ≤ 51 ∨ 92 ≤ z :=
          hside 51 92 (leRfl rfl) (by clear * - hd2_b; omega)
        have h46_not : 46 ∉ A := fun h => hfree1 ⟨0, h0, h⟩
        have h95_not4 : 95 ∈ A → 4 ∉ A := by
          intro h95 h4
          have h141 : 141 ∉ A := fun h => hfree1 ⟨95, h95, h⟩
          have h50 : 50 ∉ A := fun h => hfree1 ⟨4, h4, h⟩
          have hsub11 : A.filter (fun x => x % 13 = 11) ⊆ {11, 24, 37, 102, 115, 128} :=
            fun x hx => by
              rcases Finset.mem_filter.1 hx with ⟨hxA, hxm⟩
              have hxb := hbound x hxA
              have hxs := hmid46 x hxA
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases c1 : x = 50; · exact absurd (c1 ▸ hxA) h50
              by_cases c2 : x = 141; · exact absurd (c2 ▸ hxA) h141
              clear * - hxm hxb hxs c1 c2; omega
          have hc := (Finset.card_le_card hsub11).trans (by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_singleton])
          rw [hmod13 11 (leRfl rfl)] at hc; exact absurd hc nofun
        let base4 : Finset ℕ := (iccNat 6 45 ∪ iccNat 98 143).filter (fun x => x % 7 = 4)
        let extra4 : Finset ℕ := if 95 ∈ A then {95} else {4}
        have hsub4 : A.filter (fun x => x % 7 = 4) ⊆ base4 ∪ extra4 := fun x hx => by
          rcases Finset.mem_filter.1 hx with ⟨hxA, hxm⟩
          have hxb := hbound x hxA
          have hxs := hmid46 x hxA
          simp only [base4, extra4, Finset.mem_union, Finset.mem_filter, mem_iccNat]
          by_cases h1 : (6 ≤ x ∧ x ≤ 45) ∨ (98 ≤ x ∧ x ≤ 143)
          · exact Or.inl ⟨h1, hxm⟩
          · right
            have hc : x = 4 ∨ x = 46 ∨ x = 95 := by clear * - hxm hxb hxs h1; omega
            rcases hc with rfl | rfl | rfl
            · split_ifs with h95
              · exact absurd hxA (h95_not4 h95)
              · exact Finset.mem_singleton_self 4
            · exact absurd hxA h46_not
            · simp only [hxA, ↓reduceIte, Finset.mem_singleton]
        have hc4 := (Finset.card_le_card hsub4).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (by
            simp only [base4, Finset.filter_union]
            have hle11 : ((iccNat 6 45).filter (fun x => x % 7 = 4)).card +
                ((iccNat 98 143).filter (fun x => x % 7 = 4)).card = 11 := by
              rw [card_filter_mod_icc 6 40 7 4 (leRfl rfl) (leRfl rfl) (leRfl rfl),
                card_filter_mod_icc 98 46 7 4 (leRfl rfl) (leRfl rfl) (leRfl rfl)]; rfl
            exact (Finset.card_union_le _ _).trans (le_of_eq hle11))
            (show extra4.card ≤ 1 by dsimp only [extra4]; split_ifs <;> simp)))
        rw [hmod7 4 (leRfl rfl)] at hc4; exact absurd hc4 nofun
      · have hmid47 : ∀ z ∈ A, z ≤ 49 ∨ 94 ≤ z :=
          hside 49 94 (leRfl rfl) (by clear * - hd2_b; omega)
        have h47_not : 47 ∉ A := fun h => hfree1 ⟨0, h0, h⟩
        have h96_not : 96 ∉ A := fun h => hfree1 ⟨96, h, h143⟩
        have hsub : A.filter (fun x => x % 7 = 5) ⊆
            (iccNat 0 46 ∪ iccNat 97 143).filter (fun x => x % 7 = 5) := fun z hz => by
          rcases Finset.mem_filter.1 hz with ⟨hzA, hzm⟩
          have hzb := hbound z hzA
          refine Finset.mem_filter.2 ⟨?_, hzm⟩
          rw [Finset.mem_union, mem_iccNat, mem_iccNat]
          rcases hmid47 z hzA with c1 | c2
          · by_cases h46 : z ≤ 46; · exact Or.inl ⟨Nat.zero_le _, h46⟩
            have he : z = 47 := by clear * - c1 h46 hzm; omega
            exact absurd (he ▸ hzA) h47_not
          · by_cases h97 : 97 ≤ z; · exact Or.inr ⟨h97, hzb⟩
            have he : z = 96 := by clear * - c2 h97 hzm; omega
            exact absurd (he ▸ hzA) h96_not
        have hle12_5 : ((iccNat 0 46).filter (fun x => x % 7 = 5)).card +
            ((iccNat 97 143).filter (fun x => x % 7 = 5)).card = 12 := by
          rw [card_filter_mod_icc 0 47 7 5 (leRfl rfl) (leRfl rfl) (leRfl rfl),
            card_filter_mod_icc 97 47 7 5 (leRfl rfl) (leRfl rfl) (leRfl rfl)]; rfl
        have hc5 : (A.filter (fun x => x % 7 = 5)).card ≤ 12 := by
          refine (Finset.card_le_card hsub).trans ?_
          rw [Finset.filter_union]
          exact (Finset.card_union_le _ _).trans (le_of_eq hle12_5)
        rw [hmod7 5 (leRfl rfl)] at hc5; exact absurd hc5 nofun
      · have hmid48 : ∀ z ∈ A, z ≤ 47 ∨ 96 ≤ z :=
          hside 47 96 (leRfl rfl) (by rw [hd2e])
        have hex_asym : ∃ r < 48, (r ∈ A ∧ r + 96 ∉ A) ∨ (r ∉ A ∧ r + 96 ∈ A) := by
          by_contra hsym
          let S := (Finset.range 48).filter (fun r => r ∈ A)
          have heqA : A = S ∪ S.image (fun r => r + 96) := by
            ext z
            simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            constructor
            · intro hz
              have hzb := hbound z hz
              rcases hmid48 z hz with c1 | c2
              · exact Or.inl ⟨Nat.lt_succ_of_le c1, hz⟩
              · have hlt48 : z - 96 < 48 := by clear * - hzb; omega
                have hadd : z - 96 + 96 = z := Nat.sub_add_cancel c2
                right; refine ⟨z - 96, ⟨hlt48, ?_⟩, hadd⟩
                by_contra hn; exact hsym ⟨z - 96, hlt48, Or.inr ⟨hn, by rwa [hadd]⟩⟩
            · rintro (⟨_, hz⟩ | ⟨r, ⟨hr, hrA⟩, rfl⟩)
              · exact hz
              · by_contra hn; exact hsym ⟨r, hr, Or.inl ⟨hrA, hn⟩⟩
          have hdS : Disjoint S (S.image (fun r => r + 96)) := Finset.disjoint_left.2
            (fun x a b => by
              rcases Finset.mem_image.1 b with ⟨r, _, rfl⟩
              have ha := Finset.mem_range.1 (Finset.mem_filter.1 a).1; clear * - ha; omega)
          have h2S : A.card = 2 * S.card := by
            rw [heqA, Finset.card_union_of_disjoint hdS,
              Finset.card_image_of_injective _ (add_left_injective _), Nat.two_mul]
          rw [hcard] at h2S; clear * - h2S; omega
        rcases hex_asym with ⟨r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · apply hno
          refine hasUniqueNatOverlapPoint_of_witness (r + 48) r h1 ?_ ?_
          · rw [show ((r + 48 : ℕ) : ℤ) - (r : ℤ) = ((48 : ℕ) : ℤ) by clear * -; omega,
              inDiff_ofNat_iff]
            exact hfree1
          · intro a ha hne
            have hab := hbound a ha
            have ha_side := hmid48 a ha
            have hne96 : a ≠ r + 96 := fun h => h2 (h ▸ ha)
            rw [inDiff_nat_abs]
            set w := ((r + 48 : ℕ) : ℤ) - (a : ℤ)
            by_cases hw0 : w.natAbs = 0
            · rw [hw0]; exact inDiff_zero ⟨0, h0⟩
            · rw [inDiff_ofNat_iff]; by_contra hnf
              have hw_b : 1 ≤ w.natAbs ∧ w.natAbs < kmin ∧ w.natAbs ≠ 48 := by
                clear * - hr hab ha_side hne hne96 hw0 hkmin_eq; omega
              have h48 := honly w.natAbs hw_b.1 hw_b.2.1 hnf
              clear * - hw_b h48 hd2e; omega
        · apply hno
          refine hasUniqueNatOverlapPoint_of_witness (r + 48) (r + 96) h2 ?_ ?_
          · rw [show ((r + 48 : ℕ) : ℤ) - ((r + 96 : ℕ) : ℤ) = -((48 : ℕ) : ℤ) by
              clear * -; omega]
            intro hD; have := inDiff_neg hD; rw [neg_neg, inDiff_ofNat_iff] at this
            exact hfree1 this
          · intro a ha hne
            have hab := hbound a ha
            have ha_side := hmid48 a ha
            have hner : a ≠ r := fun h => h1 (h ▸ ha)
            rw [inDiff_nat_abs]
            set w := ((r + 48 : ℕ) : ℤ) - (a : ℤ)
            by_cases hw0 : w.natAbs = 0
            · rw [hw0]; exact inDiff_zero ⟨0, h0⟩
            · rw [inDiff_ofNat_iff]; by_contra hnf
              have hw_b : 1 ≤ w.natAbs ∧ w.natAbs < kmin ∧ w.natAbs ≠ 48 := by
                clear * - hr hab ha_side hne hner hw0 hkmin_eq; omega
              have h48 := honly w.natAbs hw_b.1 hw_b.2.1 hnf
              clear * - hw_b h48 hd2e; omega
      · rcases hmin1 47 (leRfl rfl) (leRfl rfl) with ⟨a, ha, ha47⟩
        have h1 := hbound a ha; have h2 := hbound (a + 47) ha47
        have h97 : 97 ≤ 48 + d₂ := by rw [hd2e]
        have s1 : a ≤ 46 ∨ 97 ≤ a := hside 46 97 (leRfl rfl) h97 a ha
        have s2 : a + 47 ≤ 46 ∨ 97 ≤ a + 47 := hside 46 97 (leRfl rfl) h97 (a + 47) ha47
        clear * - h1 h2 s1 s2; omega
      · exact hkill98 (fun z hz => hside 45 98 (leRfl rfl) (by rw [hd2e]) z hz)
      · exact hkill98 (fun z hz => hside 45 98 (leRfl rfl) (by rw [hd2e]) z hz)
  · exact plus_one_lower hp7 hq13 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      ⟨fun a ha => by
        have c1 := hA.1 a ha; have c2 : a ≠ 143 := fun h => h143 (h ▸ ha)
        clear * - c1 c2; omega, hA.2⟩

/-! ### Section 8: Complete classification theorems and equivalent formulations -/

/-- Exact threshold for both infinite `+1` exceptional families (`5 ≤ p`, `q = 3p - 2` or
`2q = 3p + 1`): `N(p, q) = (3p + 1)q / 2 - 1`. -/
theorem exceptional_plus_one_exact {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hexc : IsExceptionalPlusOnePair p q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A}
      ((3 * p + 1) * q / 2 - 1) := by
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by have := hexc.1; omega)
  have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by
    rcases hexc with ⟨hp5, h1 | h2⟩ <;> omega)
  have hcase : (5 ≤ p ∧ q = 3 * p - 2) ∨ (7 ≤ p ∧ 2 * q = 3 * p + 1) := by
    rcases hexc with ⟨hp5, h1 | h2⟩
    · exact Or.inl ⟨hp5, h1⟩
    · right; refine ⟨?_, h2⟩
      omega
  refine ⟨fun A hA => hasUniqueOverlapPoint_of_nat (plus_one_lower hp hq
    (hcase.elim Or.inl (fun h => Or.inr (Or.inl h))) hA), ?_⟩
  intro N hN
  by_contra hgt
  have hup : ∃ A : Finset ℕ, IsUniformPrimeSet p q ((3 * p + 1) * q / 2) A ∧
      ¬ HasUniqueOverlapPoint A := by
    rcases hcase with ⟨hp5, h1⟩ | ⟨hp7, h2⟩
    · exact exceptional_e1_upper hp5 hodd_p h1
    · exact exceptional_e2_upper hp7 hodd_p hodd_q h2
  rcases hup with ⟨A, hadm, hnot⟩
  exact hnot (hN A (isUniformPrimeSet_mono (by omega) hadm))

/-- Exact threshold for the unique sporadic prime pair `(7, 13)`: `N(7, 13) = 143`. -/
theorem sporadic_7_13_exact :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet 7 13 N A → HasUniqueOverlapPoint A}
      143 := by
  refine ⟨fun A hA => hasUniqueOverlapPoint_of_nat (sporadic_7_13_lower hA), ?_⟩
  intro N hN
  by_contra hgt
  rcases sporadic_7_13_upper with ⟨A, hadm, hnot⟩
  exact hnot (hN A (isUniformPrimeSet_mono (by omega) hadm))

/-- Exact threshold for all generic odd prime pairs `3 ≤ p < q` (not `(7, 13)` and not in either
infinite `+1` family): `N(p, q) = (3p + 1)q / 2 - 2`. -/
theorem generic_odd_prime_exact {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hnot713 : ¬ (p = 7 ∧ q = 13))
    (hnotExc : ¬ IsExceptionalPlusOnePair p q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A}
      ((3 * p + 1) * q / 2 - 2) := by
  by_cases hp_eq : p = 3
  · subst p
    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    simpa only [show (3 * 3 + 1) * q / 2 - 2 = 5 * q - 2 by omega] using
      three_prime_exact hq (by omega)
  · have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hp5 : 5 ≤ p := by omega
    simp only [IsExceptionalPlusOnePair] at hnotExc
    refine ⟨fun A hA => hasUniqueOverlapPoint_of_nat
      (odd_prime_universal_lower hp hq hp3 hpq hA), ?_⟩
    intro N hN
    by_contra hgt
    rcases generic_odd_prime_upper hp hq hp5 hpq (by omega) hnot713 with
      ⟨A, hadm, hnot⟩
    exact hnot (hN A (isUniformPrimeSet_mono (by omega) hadm))

/-- Internal helper proving the strengthened `ℕ`-witness lower bound AND integer upper bound for
ordered distinct primes `p < q`. -/
private lemma ordered_prime_classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∀ A : Finset ℕ, IsUniformPrimeSet p q (maxOverlapInterval p q) A →
      HasUniqueNatOverlapPoint A) ∧
    ∃ A : Finset ℕ, IsUniformPrimeSet p q (maxOverlapInterval p q + 1) A ∧
      ¬ HasUniqueOverlapPoint A := by
  have hmin : min p q = p := Nat.min_eq_left (by omega)
  have hmax : max p q = q := Nat.max_eq_right (by omega)
  simp only [maxOverlapInterval, hmin, hmax]
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    have hq3 : 3 ≤ q := by omega
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    exact ⟨fun A hA => even_prime_lower hq3 hqodd hA,
      by simpa only [show 3 * q - 1 + 1 = 3 * q by omega] using even_prime_upper hq3 hqodd⟩
  · have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    simp only [hp2, ↓reduceIte]
    by_cases h713 : p = 7 ∧ q = 13
    · rcases h713 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact ⟨fun A hA => sporadic_7_13_lower hA, sporadic_7_13_upper⟩
    · simp only [h713, ↓reduceIte]
      have hpos : 2 ≤ (3 * p + 1) * q / 2 := by
        have : 10 * 5 ≤ (3 * p + 1) * q := Nat.mul_le_mul (by omega) (by omega); omega
      by_cases hexc : 5 ≤ p ∧ (q = 3 * p - 2 ∨ 2 * q = 3 * p + 1)
      · rw [if_pos hexc,
          show (3 * p + 1) * q / 2 - 1 + 1 = (3 * p + 1) * q / 2 by omega]
        rcases hexc with ⟨hp5, h1 | h2⟩
        · exact ⟨fun A hA => plus_one_lower hp hq (Or.inl ⟨hp5, h1⟩) hA,
            exceptional_e1_upper hp5 hodd_p h1⟩
        · have hp7 : 7 ≤ p := by omega
          exact ⟨fun A hA => plus_one_lower hp hq (Or.inr (Or.inl ⟨hp7, h2⟩)) hA,
            exceptional_e2_upper hp7 hodd_p hodd_q h2⟩
      · rw [if_neg hexc,
          show (3 * p + 1) * q / 2 - 2 + 1 = (3 * p + 1) * q / 2 - 1 by omega]
        refine ⟨fun A hA => odd_prime_universal_lower hp hq hp3 hpq hA, ?_⟩
        by_cases hp3_eq : p = 3
        · subst p
          have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
          simpa only [show (3 * 3 + 1) * q / 2 - 1 = 5 * q - 1 by omega] using
            three_prime_upper hq (by omega)
        · exact generic_odd_prime_upper hp hq (by omega) hpq (by omega) h713

/-- Complete resolution of MathOverflow 449542: for all distinct primes `p` and `q`,
`maxOverlapInterval p q` is the largest `N : ℕ` such that every admissible `A ⊆ [0, N]` satisfies
`HasUniqueOverlapPoint A`. -/
theorem mathoverflow_449542 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A}
      (maxOverlapInterval p q) := by
  have hwlog : ∀ r s : ℕ, r.Prime → s.Prime → r < s →
      IsGreatest
        {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet r s N A → HasUniqueOverlapPoint A}
        (maxOverlapInterval r s) := by
    intro r s hr hs hrs
    rcases ordered_prime_classification hr hs hrs with ⟨hlo, A, hadm, hnot⟩
    refine ⟨fun B hB => hasUniqueOverlapPoint_of_nat (hlo B hB), fun N hN => ?_⟩
    by_contra hgt
    exact hnot (hN A (isUniformPrimeSet_mono (by omega) hadm))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hwlog p q hp hq hlt
  · rw [maxOverlapInterval_comm]
    have hset : {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A} =
        {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet q p N A → HasUniqueOverlapPoint A} := by
      ext N; simp only [Set.mem_ofPred_eq, isUniformPrimeSet_comm]
    rw [hset]
    exact hwlog q p hq hp hgt

/-- Strengthened natural-number witness classification: restricting `x` to `ℕ` yields the exact
same threshold `maxOverlapInterval p q` for all distinct primes `p` and `q`. -/
theorem mathoverflow_449542_nat (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueNatOverlapPoint A}
      (maxOverlapInterval p q) := by
  have hwlog : ∀ r s : ℕ, r.Prime → s.Prime → r < s →
      IsGreatest
        {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet r s N A → HasUniqueNatOverlapPoint A}
        (maxOverlapInterval r s) := by
    intro r s hr hs hrs
    rcases ordered_prime_classification hr hs hrs with ⟨hlo, A, hadm, hnot⟩
    refine ⟨hlo, fun N hN => ?_⟩
    by_contra hgt
    exact hnot (hasUniqueOverlapPoint_of_nat (hN A (isUniformPrimeSet_mono (by omega) hadm)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hwlog p q hp hq hlt
  · rw [maxOverlapInterval_comm]
    have hset : {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueNatOverlapPoint A} =
        {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet q p N A → HasUniqueNatOverlapPoint A} := by
      ext N; simp only [Set.mem_ofPred_eq, isUniformPrimeSet_comm]
    rw [hset]
    exact hwlog q p hq hp hgt

/-- Equivalent disjoint-translate covering classification: requiring an integer `x` covered by a
unique translate of `A` disjoint from `A` yields the exact same threshold `maxOverlapInterval p q`
for all distinct primes `p` and `q`. -/
theorem mathoverflow_449542_disjoint_translate (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueDisjointTranslateCover A}
      (maxOverlapInterval p q) := by
  have hset :
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueDisjointTranslateCover A} =
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A} := by
    ext N
    refine ⟨fun h A hA => ?_, fun h A hA => ?_⟩
    · have hc : 2 ≤ A.card := by
        rw [hA.2.2.1]; exact (leRfl rfl).trans (Nat.mul_le_mul hp.two_le hq.two_le)
      exact (hasUniqueOverlapPoint_iff_disjointTranslateCover hc).2 (h A hA)
    · have hc : 2 ≤ A.card := by
        rw [hA.2.2.1]; exact (leRfl rfl).trans (Nat.mul_le_mul hp.two_le hq.two_le)
      exact (hasUniqueOverlapPoint_iff_disjointTranslateCover hc).1 (h A hA)
  rw [hset]
  exact mathoverflow_449542 p q hp hq hne

end Mathoverflow449542

end
