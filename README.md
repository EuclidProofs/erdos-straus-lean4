# Erdős–Straus Conjecture in Lean 4

**Euclids Math Research** — Pure Lean 4 formalization of the Erdős–Straus Conjecture (`leanprover/lean4:v4.36.0`, zero Mathlib dependencies, zero `sorry`, zero custom axioms).

> **Mathematical Status:** The full Erdős–Straus Conjecture (1948) remains an **open problem** in number theory. This repository formally proves Mordell's 840 reduction (covering 834/840 = **99.29%** of all natural numbers $n \ge 2$) together with a kernel-certified verification for every integer $2 \le n \le 1000$.

## Problem Statement

For every integer $n \ge 2$, there exist positive integers $x, y, z$ such that:
$$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$$

Formalized in exact cleared-denominator form over $\mathbb{N}$ in [`EuclidsMath/ErdosStraus.lean`](EuclidsMath/ErdosStraus.lean):
```lean
def ErdosStraus (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)
```

## Verified Theorems (17 Exported)

| Category | Theorems | Summary |
|---|---|---|
| **Core & Witness Checker** | `erdos_straus_mul`, `erdos_straus_of_check` | Divisibility closure ($d \mid n$) and sound Boolean witness checker |
| **Parametric Modular Families** | `erdos_straus_even`, `erdos_straus_mod4_eq3`, `erdos_straus_mod8_eq5`, `erdos_straus_mod3_eq0`, `erdos_straus_mod12_eq5`, `erdos_straus_mod3_eq2`, `erdos_straus_mod5_eq0`, `erdos_straus_mod120_eq73`, `erdos_straus_mod120_eq97`, `erdos_straus_mod7_eq0`, `erdos_straus_mod168_eq73`, `erdos_straus_mod168_eq145`, `erdos_straus_mod28_eq13` | Explicit symbolic constructions covering modular residue classes |
| **Mordell's 840 Reduction** | `erdos_straus_mordell_840` | Proves `ErdosStraus n` for all $n \ge 2$ outside Mordell's 6 residue classes $\{1, 121, 169, 289, 361, 529\} \pmod{840}$ (**834/840 = 99.29%** of $\mathbb{N}$) |
| **Bounded Verification** | `erdos_straus_up_to_1000` | Proves `∀ n : Nat, 2 ≤ n → n ≤ 1000 → ErdosStraus n` inside the Lean 4 kernel |

## Axioms & Soundness

All 17 exported theorems compile with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms. Running `#print axioms` confirms every theorem depends exclusively on standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`, or axiom-free `[]` for `erdos_straus_of_check`).

## Build & Verify

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.36.0`):

```bash
lake clean && lake build
```
