module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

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

/-- For every finite set `A ⊆ ℕ` of size at least `2`, the unique-overlap property is equivalent
to the existence of an integer covered by a unique translate of `A` disjoint from `A`. -/
theorem hasUniqueOverlapPoint_iff_disjointTranslateCover {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    HasUniqueOverlapPoint A ↔ HasUniqueDisjointTranslateCover A := by
  sorry

/-- Symmetry of the closed-form threshold: `maxOverlapInterval p q = maxOverlapInterval q p`. -/
theorem maxOverlapInterval_comm (p q : ℕ) :
    maxOverlapInterval p q = maxOverlapInterval q p := by
  sorry

/-- Verification of the explicit example from MathOverflow 449542: for `p = 2`, `q = 3`,
`A = {0, 4, 5, 9, 11, 16}` is admissible on `[0, 16]` and `x = 7` satisfies `x - a ∈ A - A` for
every `a ∈ A \ {a₀}` with the unique element `a₀ = 4`. -/
theorem itay_example_unique_overlap :
    let A : Finset ℕ := {0, 4, 5, 9, 11, 16}
    IsUniformPrimeSet 2 3 16 A ∧
      ∃! a₀ : ℕ, a₀ ∈ A ∧
        ∀ a ∈ A, a ≠ a₀ → ∃ b ∈ A, ∃ c ∈ A, (7 : ℤ) - (a : ℤ) = (b : ℤ) - (c : ℤ) := by
  sorry

/-- Exact interval threshold for `p = 2` and every odd prime `q`: `N(2, q) = 3 * q - 1`. -/
theorem even_prime_exact {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet 2 q N A → HasUniqueOverlapPoint A}
      (3 * q - 1) := by
  sorry

/-- Universal lower bound for all distinct odd primes `3 ≤ p < q`: every admissible set
`A ⊆ [0, (3p + 1)q / 2 - 2]` satisfies `HasUniqueNatOverlapPoint A`. -/
theorem odd_prime_universal_lower {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) {A : Finset ℕ}
    (hA : IsUniformPrimeSet p q ((3 * p + 1) * q / 2 - 2) A) :
    HasUniqueNatOverlapPoint A := by
  sorry

/-- Exact interval threshold for `p = 3` and every prime `q ≥ 5`: `N(3, q) = 5 * q - 2`. -/
theorem three_prime_exact {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet 3 q N A → HasUniqueOverlapPoint A}
      (5 * q - 2) := by
  sorry

/-- Exact threshold for both infinite `+1` exceptional families (`5 ≤ p`, `q = 3p - 2` or
`2q = 3p + 1`): `N(p, q) = (3p + 1)q / 2 - 1`. -/
theorem exceptional_plus_one_exact {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hexc : IsExceptionalPlusOnePair p q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A}
      ((3 * p + 1) * q / 2 - 1) := by
  sorry

/-- Exact threshold for the unique sporadic prime pair `(7, 13)`: `N(7, 13) = 143`. -/
theorem sporadic_7_13_exact :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet 7 13 N A → HasUniqueOverlapPoint A}
      143 := by
  sorry

/-- Exact threshold for all generic odd prime pairs `3 ≤ p < q` (not `(7, 13)` and not in either
infinite `+1` family): `N(p, q) = (3p + 1)q / 2 - 2`. -/
theorem generic_odd_prime_exact {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hnot713 : ¬ (p = 7 ∧ q = 13))
    (hnotExc : ¬ IsExceptionalPlusOnePair p q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A}
      ((3 * p + 1) * q / 2 - 2) := by
  sorry

/-- Complete resolution of MathOverflow 449542: for all distinct primes `p` and `q`,
`maxOverlapInterval p q` is the largest `N : ℕ` such that every admissible `A ⊆ [0, N]` satisfies
`HasUniqueOverlapPoint A`. -/
theorem mathoverflow_449542 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueOverlapPoint A}
      (maxOverlapInterval p q) := by
  sorry

/-- Strengthened natural-number witness classification: restricting `x` to `ℕ` yields the exact
same threshold `maxOverlapInterval p q` for all distinct primes `p` and `q`. -/
theorem mathoverflow_449542_nat (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueNatOverlapPoint A}
      (maxOverlapInterval p q) := by
  sorry

/-- Equivalent disjoint-translate covering classification: requiring an integer `x` covered by a
unique translate of `A` disjoint from `A` yields the exact same threshold `maxOverlapInterval p q`
for all distinct primes `p` and `q`. -/
theorem mathoverflow_449542_disjoint_translate (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    IsGreatest
      {N : ℕ | ∀ A : Finset ℕ, IsUniformPrimeSet p q N A → HasUniqueDisjointTranslateCover A}
      (maxOverlapInterval p q) := by
  sorry

end Mathoverflow449542

end
