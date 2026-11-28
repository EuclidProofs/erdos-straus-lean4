<div align="center">

# Formal Verification of Mordell's 840 Reduction and Bounded Certification for the Erdős–Straus Conjecture

**Euclids Math Research**  
[`github.com/EuclidProofs`](https://github.com/EuclidProofs) · `@Euclids`

| Toolchain | Formalization | Verification Status | Axioms |
| :--- | :--- | :--- | :--- |
| Lean `4.36.0` (Pure Core, no Mathlib) | `EuclidsMath/ErdosStraus.lean` | **17 / 17 Theorems Proved** (Zero `sorry`) | Standard Lean 4 only |

</div>

---

## Abstract

The Erdős–Straus Conjecture (1948) asserts that for every integer $n \ge 2$, the fraction $4/n$ admits an Egyptian fraction decomposition into three unit fractions, $4/n = 1/x + 1/y + 1/z$, with $x, y, z \in \mathbb{Z}_{>0}$. We present a self-contained, dependency-free Lean 4 formalization establishing two principal results: (i) **Mordell's 840 Reduction**, proving via explicit symbolic parametric identities that the conjecture holds for every $n \ge 2$ outside the six quadratic-residue congruence classes $\{1, 121, 169, 289, 361, 529\} \pmod{840}$ — covering $834/840 \approx 99.29\%$ of all natural numbers — and (ii) a **kernel-certified bounded verification** proving the conjecture for every integer $2 \le n \le 1000$. All 17 exported theorems compile cleanly under `lake clean && lake build` with zero `sorry`, zero `native_decide`, and zero custom axioms.

---

## 1. Formal Problem Statement

**Conjecture (Erdős–Straus, 1948).** For every integer $n \ge 2$, there exist positive integers $x, y, z \in \mathbb{Z}_{>0}$ such that

$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}.
$$

Clearing denominators over $\mathbb{N}$ yields the exact Diophantine formulation formalized in [`EuclidsMath/ErdosStraus.lean`](EuclidsMath/ErdosStraus.lean):

$$
\operatorname{ErdosStraus}(n) \iff \exists\, x, y, z \in \mathbb{N},\; (x > 0) \land (y > 0) \land (z > 0) \land \bigl(4xyz = n(yz + xz + xy)\bigr).
$$

```lean
def ErdosStraus (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)
```

---

## 2. Main Theorems

**Lemma 2.1 (Divisibility Closure — `erdos_straus_mul`).**  
If $\operatorname{ErdosStraus}(d)$ holds and $q > 0$, then $\operatorname{ErdosStraus}(dq)$ holds.

**Lemma 2.2 (Sound Witness Checker — `erdos_straus_of_check`).**  
If `checkErdosStraus n x y z = true`, then $\operatorname{ErdosStraus}(n)$ holds.

**Proposition 2.3 (Symbolic Parametric Modular Families).**  
Explicit closed-form algebraic identities prove $\operatorname{ErdosStraus}(n)$ for each of the following infinite congruence families:

| Lean Identifier | Congruence Family | Symbolic Decomposition $4/n = 1/x + 1/y + 1/z$ |
| :--- | :--- | :--- |
| `erdos_straus_even` | $n = 2k \ge 2$ | $\frac{1}{k} + \frac{1}{2k} + \frac{1}{2k}$ |
| `erdos_straus_mod4_eq3` | $n = 4k + 3$ | $\frac{1}{k+1} + \frac{1}{2(k+1)(4k+3)} + \frac{1}{2(k+1)(4k+3)}$ |
| `erdos_straus_mod8_eq5` | $n = 8k + 5$ | $\frac{1}{2(k+1)} + \frac{1}{(k+1)(8k+5)} + \frac{1}{2(k+1)(8k+5)}$ |
| `erdos_straus_mod3_eq0` | $n = 3k \ge 3$ | $\frac{1}{k} + \frac{1}{6k} + \frac{1}{6k}$ |
| `erdos_straus_mod12_eq5` | $n = 12k + 5$ | $\frac{1}{3k+2} + \frac{1}{(3k+2)(4k+2)} + \frac{1}{(3k+2)(4k+2)(12k+5)}$ |
| `erdos_straus_mod3_eq2` | $n \equiv 2 \pmod{3}$ | Combined from $\bmod\, 2$, $\bmod\, 4$, and $\bmod\, 12$ |
| `erdos_straus_mod5_eq0` | $n = 5k \ge 5$ | $\frac{1}{2k} + \frac{1}{4k} + \frac{1}{20k}$ |
| `erdos_straus_mod120_eq73` | $n \equiv 73 \pmod{120}$ | Parametric $n \equiv 1 \pmod{24} \land n \equiv 3 \pmod{5}$ family |
| `erdos_straus_mod120_eq97` | $n \equiv 97 \pmod{120}$ | Parametric $n \equiv 1 \pmod{24} \land n \equiv 2 \pmod{5}$ family |
| `erdos_straus_mod7_eq0` | $n = 7k \ge 7$ | $\frac{1}{2k} + \frac{1}{14k} + \frac{1}{14k}$ (via $n=7$ scaling) |
| `erdos_straus_mod168_eq73` | $n \equiv 73 \pmod{168}$ | Parametric $n \equiv 1 \pmod{24} \land n \equiv 3 \pmod{7}$ family |
| `erdos_straus_mod168_eq145` | $n \equiv 145 \pmod{168}$ | Parametric $n \equiv 1 \pmod{24} \land n \equiv 5 \pmod{7}$ family |
| `erdos_straus_mod28_eq13` | $n \equiv 13 \pmod{28}$ | Parametric $n \equiv 1 \pmod{4} \land n \equiv 6 \pmod{7}$ family |

**Theorem 2.4 (Mordell's 840 Reduction — `erdos_straus_mordell_840`).**  
For every natural number $n \ge 2$, if

$$
n \bmod 840 \notin \{1, 121, 169, 289, 361, 529\},
$$

then $\operatorname{ErdosStraus}(n)$ holds. Note that the six surviving residues are precisely the squares of primes coprime to $840$: $1^2, 11^2, 13^2, 17^2, 19^2, 23^2 \pmod{840}$.

**Theorem 2.5 (Kernel-Certified Bounded Verification — `erdos_straus_up_to_1000`).**  
For every natural number $n$ satisfying $2 \le n \le 1000$, $\operatorname{ErdosStraus}(n)$ holds:

$$
\forall\, n \in \mathbb{N},\quad 2 \le n \le 1000 \implies \operatorname{ErdosStraus}(n).
$$

---

## 3. Proof Architecture & Methodology

1. **Mod-24 Core Filter:** Combining `erdos_straus_even` ($n \equiv 0 \pmod 2$), `erdos_straus_mod4_eq3` ($n \equiv 3 \pmod 4$), `erdos_straus_mod8_eq5` ($n \equiv 5 \pmod 8$), `erdos_straus_mod3_eq0`, and `erdos_straus_mod3_eq2` eliminates $23/24$ of all residue classes modulo $24$, leaving only $n \equiv 1 \pmod{24}$.
2. **Mod-5 and Mod-7 Quadratic-Residue Sieves:** Intersecting $n \equiv 1 \pmod{24}$ with $n \bmod 5$ eliminates $n \equiv 0, 2, 3 \pmod 5$ (leaving $n \equiv 1, 4 \pmod 5$, i.e., quadratic residues mod $5$). Intersecting with $n \bmod 7$ eliminates $n \equiv 0, 3, 5, 6 \pmod 7$ (leaving $n \equiv 1, 2, 4 \pmod 7$, i.e., quadratic residues mod $7$). By the Chinese Remainder Theorem, $840 = 24 \times 5 \times 7$ leaves exactly $1 \times 2 \times 3 = 6$ surviving classes: $\{1, 121, 169, 289, 361, 529\} \pmod{840}$.
3. **Bounded Certification ($2 \le n \le 1000$):** `erdos_straus_mordell_840` immediately resolves $993$ of the $999$ integers in $[2, 1000]$; the remaining integers falling in the six Mordell classes are discharged individually via `erdos_straus_of_check` with kernel-evaluated `decide`.

---

## 4. Kernel Verification & Axiom Audit

All 17 exported theorems in `EuclidsMath.ErdosStraus` were audited with `#print axioms` and a source scan:

| Metric | Result |
| :--- | :--- |
| Clean Build (`lake clean && lake build`) | **Passed** (exit code `0`, zero warnings) |
| `sorry` / `admit` / `axiom` / `unsafe` / `native_decide` | **0 occurrences** |
| Axiom-free (`[]`) | `erdos_straus_of_check` (1 theorem) |
| Standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`) | `erdos_straus_mul`, 13 modular families, `erdos_straus_mordell_840`, `erdos_straus_up_to_1000` (16 theorems) |

---

## 5. Reproducibility

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.36.0`):

```bash
lake clean && lake build
```

To audit axioms directly in Lean:

```bash
lake env lean --stdin <<'EOF'
import EuclidsMath.ErdosStraus
#print axioms EuclidsMath.erdos_straus_mordell_840
#print axioms EuclidsMath.erdos_straus_up_to_1000
EOF
```

---

## 6. Status & Open Frontier

- **Formally Proved:** Mordell's 840 reduction ($834/840 = 99.29\%$ of $\mathbb{N}$) and full verification for $2 \le n \le 1000$.
- **Open Problem:** The general Erdős–Straus Conjecture remains open for all $n \ge 2$. Computational checks have verified the conjecture up to $10^{17}$ (Salez, 2014), and Vaughan (1970) proved that the number of exceptions up to $N$ is $O(N / \exp(c (\log N)^{2/3}))$, yet a complete proof covering all six Mordell residue classes remains unknown.

---

## References

1. P. Erdős, *Az $\frac{1}{x_1} + \frac{1}{x_2} + \dots + \frac{1}{x_n} = \frac{a}{b}$ egyenlet egész számú megoldásairól* (On a Diophantine equation), Mat. Lapok **1** (1950), 192–210.
2. L. J. Mordell, *Diophantine Equations*, Academic Press, London–New York (1969), Ch. 30.
3. R. C. Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika **17** (1970), 193–198.
4. S. E. Salez, *The Erdős–Straus conjecture: New modular equations and checking up to $N = 10^{17}$*, Master's thesis, Université de Lyon (2014).
