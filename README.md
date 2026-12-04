# Exact Interval Threshold for Uniformly Distributed Prime-Product Sets with the Unique Overlap Property

Lean 4 and Mathlib formalization of a complete closed-form resolution of
[MathOverflow question 449542](https://mathoverflow.net/questions/449542) (*Largest interval
containing family of sets with an overlap property*, posed by Itay on June 25, 2023), together with
a self-contained 24-page mathematical paper at
[`paper/mathoverflow_449542.pdf`](paper/mathoverflow_449542.pdf) (LaTeX source at
[`paper/mathoverflow_449542.tex`](paper/mathoverflow_449542.tex)).

## Mathematical Summary

For distinct primes $p$ and $q$ and a non-negative integer $N$, let $\mathcal{F}_{p, q}(N)$ denote
the family of all subsets $A \subseteq \{0, 1, \ldots, N\}$ with $0 \in A$, $|A| = pq$, $q$
elements in each residue class modulo $p$, and $p$ elements in each residue class modulo $q$. A
finite set $A \subseteq \mathbb{N}$ has the *unique overlap property* if there exist $x \in
\mathbb{Z}$ and a unique $a_0 \in A$ such that $x - a \in A - A$ for every $a \in A \setminus
\{a_0\}$; when $|A| \ge 2$, this is equivalent to the existence of $x \in \mathbb{Z}$ and a unique
shift $t \in \mathbb{Z}$ with $x \in t + A$ and $(t + A) \cap A = \emptyset$.

Writing $r = \min(p, q)$ and $s = \max(p, q)$, we prove that the largest $N = N(p, q)$ for which
every $A \in \mathcal{F}_{p, q}(N)$ has the unique overlap property is given for all distinct
primes by:

- $N(p, q) = 3s - 1$ when $r = 2$;
- $N(p, q) = 143$ for the unique sporadic pair $(r, s) = (7, 13)$ (where a 91-element four-chain
  set on $[0, 144]$ omitting differences $\{47, 49, 143\}$ certifies sharpness);
- $N(p, q) = (3r + 1)s / 2 - 1$ for the two infinite exceptional $+1$ families $r \ge 5$ with
  $s = 3r - 2$ or $2s = 3r + 1$;
- $N(p, q) = (3r + 1)s / 2 - 2$ for all remaining distinct prime pairs (including all $r = 3$).

Moreover, the threshold is unchanged when $x$ is restricted to $\mathbb{N}$ and under the
equivalent disjoint-translate covering formulation.

## Public Declarations in `Mathoverflow449542.lean`

All six definitions and twelve exported theorems live in namespace `Mathoverflow449542` inside
[`Mathoverflow449542.lean`](Mathoverflow449542.lean) and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound` (with zero `sorry`s and zero custom axioms):

| Declaration | Line | Role |
| --- | --- | --- |
| `IsUniformPrimeSet` | [`Mathoverflow449542.lean#L35`](Mathoverflow449542.lean#L35) | Admissible family $\mathcal{F}_{p, q}(N)$ |
| `HasUniqueOverlapPoint` | [`Mathoverflow449542.lean#L42`](Mathoverflow449542.lean#L42) | Unique overlap property ($x \in \mathbb{Z}$) |
| `HasUniqueNatOverlapPoint` | [`Mathoverflow449542.lean#L47`](Mathoverflow449542.lean#L47) | Strengthened property ($x \in \mathbb{N}$) |
| `HasUniqueDisjointTranslateCover` | [`Mathoverflow449542.lean#L53`](Mathoverflow449542.lean#L53) | Unique disjoint-translate cover property |
| `IsExceptionalPlusOnePair` | [`Mathoverflow449542.lean#L60`](Mathoverflow449542.lean#L60) | Exceptional $+1$ families $s = 3r - 2$ and $2s = 3r + 1$ ($r \ge 5$) |
| `maxOverlapInterval` | [`Mathoverflow449542.lean#L64`](Mathoverflow449542.lean#L64) | Four-regime closed form $N(p, q)$ |
| `hasUniqueOverlapPoint_iff_disjointTranslateCover` | [`Mathoverflow449542.lean#L254`](Mathoverflow449542.lean#L254) | Equivalence for all finite sets with $\|A\| \ge 2$ (Proposition 1.4) |
| `maxOverlapInterval_comm` | [`Mathoverflow449542.lean#L288`](Mathoverflow449542.lean#L288) | Symmetry $N(p, q) = N(q, p)$ |
| `itay_example_unique_overlap` | [`Mathoverflow449542.lean#L304`](Mathoverflow449542.lean#L304) | Itay's $(2, 3)$ example $\{0, 4, 5, 9, 11, 16\}$ |
| `even_prime_exact` | [`Mathoverflow449542.lean#L825`](Mathoverflow449542.lean#L825) | Exact threshold $N(2, q) = 3q - 1$ for odd prime $q$ (Theorem 2.4) |
| `odd_prime_universal_lower` | [`Mathoverflow449542.lean#L1787`](Mathoverflow449542.lean#L1787) | Universal odd-prime lower bound $(3p + 1)q / 2 - 2$ (Theorem 3.7) |
| `three_prime_exact` | [`Mathoverflow449542.lean#L2112`](Mathoverflow449542.lean#L2112) | Exact threshold $N(3, q) = 5q - 2$ for prime $q \ge 5$ (Theorem 4.1) |
| `exceptional_plus_one_exact` | [`Mathoverflow449542.lean#L8074`](Mathoverflow449542.lean#L8074) | Exact $+1$ threshold $(3r + 1)s / 2 - 1$ (Theorem 6.4) |
| `sporadic_7_13_exact` | [`Mathoverflow449542.lean#L8100`](Mathoverflow449542.lean#L8100) | Exact sporadic threshold $N(7, 13) = N(13, 7) = 143$ (Theorem 7.1) |
| `generic_odd_prime_exact` | [`Mathoverflow449542.lean#L8112`](Mathoverflow449542.lean#L8112) | Exact generic odd threshold $(3r + 1)s / 2 - 2$ (Theorem 5.9) |
| `mathoverflow_449542` | [`Mathoverflow449542.lean#L8184`](Mathoverflow449542.lean#L8184) | Main `IsGreatest` classification for all distinct primes (Theorem 1.2) |
| `mathoverflow_449542_nat` | [`Mathoverflow449542.lean#L8208`](Mathoverflow449542.lean#L8208) | Strengthened classification with $x \in \mathbb{N}$ (Corollary 1.3) |
| `mathoverflow_449542_disjoint_translate` | [`Mathoverflow449542.lean#L8233`](Mathoverflow449542.lean#L8233) | Disjoint-translate cover classification (Proposition 1.4) |

## Repository Structure and Building

- `Mathoverflow449542.lean`: complete self-contained proof (`8,254` lines).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: independent kernel-verification harness for
  all `12` exported theorems via [`comparator`](https://github.com/leanprover/comparator).
- `formalization.yaml`: [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata and
  declaration alignment.
- `paper/mathoverflow_449542.tex`, `paper/mathoverflow_449542.pdf`: self-contained 24-page AMS
  paper.

With [`elan`](https://github.com/leanprover/elan) installed (toolchain
`leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`):

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
