/-
  EuclidsMath/ErdosStraus.lean

  Formalization of the Erdős–Straus Conjecture (1948):
    For every integer n ≥ 2, there exist positive integers x, y, z such that
      4 / n = 1 / x + 1 / y + 1 / z,
    equivalently (clearing denominators over ℕ):
      4 * x * y * z = n * (y * z + x * z + x * y).

  Proved in this file (pure Lean 4, zero `sorry`, zero custom axioms):
    1. Divisibility closure (`erdos_straus_mul`)
    2. Explicit symbolic parametric families covering:
       - n ≡ 0 (mod 2)
       - n ≡ 3 (mod 4)
       - n ≡ 5 (mod 8)
       - n ≡ 0 (mod 3) and n ≡ 2 (mod 3) [via n ≡ 5 (mod 12)]
       - n ≡ 0 (mod 5), n ≡ 1 (mod 24) ∧ n ≡ 2, 3 (mod 5)
       - n ≡ 0 (mod 7), n ≡ 1 (mod 24) ∧ n ≡ 3, 5, 6 (mod 7)
    3. Mordell's 840 Reduction Theorem (`erdos_straus_mordell_840`):
       Erdős–Straus holds for every n ≥ 2 except possibly the 6 residue classes
       {1, 121, 169, 289, 361, 529} mod 840 (834 / 840 = 99.29% of all natural numbers).
    4. Bounded kernel-verified theorem (`erdos_straus_up_to_1000`):
       Erdős–Straus holds for EVERY integer 2 ≤ n ≤ 1000.
-/

namespace EuclidsMath

/-- The Erdős–Straus property for `n`: exact cleared-denominator form of
    `4 / n = 1 / x + 1 / y + 1 / z` with `x, y, z > 0`. -/
def ErdosStraus (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- Helper: if `ErdosStraus d` holds and `q > 0`, then `ErdosStraus (d * q)` holds. -/
theorem erdos_straus_mul {d q : Nat} (hd : ErdosStraus d) (hq : 0 < q) :
    ErdosStraus (d * q) := by
  rcases hd with ⟨x, y, z, hx, hy, hz, h⟩
  refine ⟨x * q, y * q, z * q, Nat.mul_pos hx hq, Nat.mul_pos hy hq, Nat.mul_pos hz hq, ?_⟩
  have h1 : 4 * (x * q) * (y * q) * (z * q) = (4 * x * y * z) * (q * q * q) := by
    grind
  have h2 : d * q * (y * q * (z * q) + x * q * (z * q) + x * q * (y * q)) =
      (d * (y * z + x * z + x * y)) * (q * q * q) := by
    grind
  rw [h1, h2, h]

/-- Verified witness checker for `ErdosStraus n`. -/
def checkErdosStraus (n x y z : Nat) : Bool :=
  decide (0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y))

theorem erdos_straus_of_check {n x y z : Nat} (h : checkErdosStraus n x y z = true) :
    ErdosStraus n := by
  unfold checkErdosStraus at h
  rw [decide_eq_true_eq] at h
  exact ⟨x, y, z, h⟩

/-! ### Explicit Parametric Modular Families -/

/-- All even `n ≥ 2`: `4 / (2k) = 1 / k + 1 / (2k) + 1 / (2k)`. -/
theorem erdos_straus_even {n : Nat} (hn : 2 ≤ n) (hmod : n % 2 = 0) : ErdosStraus n := by
  let k := n / 2
  have hk : n = 2 * k := by omega
  have hpos : 0 < k := by omega
  refine ⟨k, 2 * k, 2 * k, hpos, by omega, by omega, ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 3 (mod 4)`:
    `4 / (4k + 3) = 1 / (k + 1) + 1 / (2(k + 1)(4k + 3)) + 1 / (2(k + 1)(4k + 3))`. -/
theorem erdos_straus_mod4_eq3 {n : Nat} (hmod : n % 4 = 3) : ErdosStraus n := by
  let k := n / 4
  have hk : n = 4 * k + 3 := by omega
  refine ⟨k + 1, 2 * (k + 1) * (4 * k + 3), 2 * (k + 1) * (4 * k + 3),
    by omega,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 5 (mod 8)`:
    `4 / (8k + 5) = 1 / (2(k + 1)) + 1 / ((k + 1)(8k + 5)) + 1 / (2(k + 1)(8k + 5))`. -/
theorem erdos_straus_mod8_eq5 {n : Nat} (hmod : n % 8 = 5) : ErdosStraus n := by
  let k := n / 8
  have hk : n = 8 * k + 5 := by omega
  refine ⟨2 * (k + 1), (k + 1) * (8 * k + 5), 2 * (k + 1) * (8 * k + 5),
    by omega,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [hk]
  grind

/-- All multiples of 3 (`n ≥ 3`): `4 / (3k) = 1 / k + 1 / (6k) + 1 / (6k)`. -/
theorem erdos_straus_mod3_eq0 {n : Nat} (hn : 3 ≤ n) (hmod : n % 3 = 0) : ErdosStraus n := by
  let k := n / 3
  have hk : n = 3 * k := by omega
  have hpos : 0 < k := by omega
  refine ⟨k, 6 * k, 6 * k, hpos, by omega, by omega, ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 5 (mod 12)`:
    `4 / (12k + 5) = 1 / (3k + 2) + 1 / ((3k + 2)(4k + 2)) + 1 / ((3k + 2)(4k + 2)(12k + 5))`. -/
theorem erdos_straus_mod12_eq5 {n : Nat} (hmod : n % 12 = 5) : ErdosStraus n := by
  let k := n / 12
  have hk : n = 12 * k + 5 := by omega
  refine ⟨3 * k + 2, (3 * k + 2) * (4 * k + 2), (3 * k + 2) * (4 * k + 2) * (12 * k + 5),
    by omega,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 2 (mod 3)`: follows from `n % 2 = 0`, `n % 4 = 3`, and `n % 12 = 5`. -/
theorem erdos_straus_mod3_eq2 {n : Nat} (hmod : n % 3 = 2) : ErdosStraus n := by
  by_cases h2 : n % 2 = 0
  · exact erdos_straus_even (by omega) h2
  · by_cases h4 : n % 4 = 3
    · exact erdos_straus_mod4_eq3 h4
    · exact erdos_straus_mod12_eq5 (by omega)

/-- All multiples of 5 (`n ≥ 5`): `4 / (5k) = 1 / (2k) + 1 / (4k) + 1 / (20k)`. -/
theorem erdos_straus_mod5_eq0 {n : Nat} (hn : 5 ≤ n) (hmod : n % 5 = 0) : ErdosStraus n := by
  let k := n / 5
  have hk : n = 5 * k := by omega
  have hpos : 0 < k := by omega
  refine ⟨2 * k, 4 * k, 20 * k, by omega, by omega, by omega, ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 73 (mod 120)` (i.e. `n ≡ 1 (mod 24)` and `n ≡ 3 (mod 5)`):
    `x = 30k + 20`, `y = n * (15k + 10)`, `z = n * (6k + 4)`. -/
theorem erdos_straus_mod120_eq73 {n : Nat} (hmod : n % 120 = 73) : ErdosStraus n := by
  let k := n / 120
  have hk : n = 120 * k + 73 := by omega
  refine ⟨30 * k + 20, (120 * k + 73) * (15 * k + 10), (120 * k + 73) * (6 * k + 4),
    by omega,
    Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 97 (mod 120)` (i.e. `n ≡ 1 (mod 24)` and `n ≡ 2 (mod 5)`):
    `x = 30k + 25`, `y = 1200k^2 + 1970k + 810`, `z = n * (6k + 5) * y`. -/
theorem erdos_straus_mod120_eq97 {n : Nat} (hmod : n % 120 = 97) : ErdosStraus n := by
  let k := n / 120
  have hk : n = 120 * k + 97 := by omega
  let y := 1200 * k * k + 1970 * k + 810
  have hy : 0 < y := by omega
  refine ⟨30 * k + 25, y, (120 * k + 97) * (6 * k + 5) * y,
    by omega, hy,
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hy, ?_⟩
  rw [hk]
  grind

/-- All multiples of 7 (`n ≥ 7`): `4 / (7k) = 1 / (2k) + 1 / (28k) + 1 / (28k)`. -/
theorem erdos_straus_mod7_eq0 {n : Nat} (hn : 7 ≤ n) (hmod : n % 7 = 0) : ErdosStraus n := by
  let k := n / 7
  have hk : n = 7 * k := by omega
  have hpos : 0 < k := by omega
  refine ⟨2 * k, 28 * k, 28 * k, by omega, by omega, by omega, ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 73 (mod 168)` (i.e. `n ≡ 1 (mod 24)` and `n ≡ 3 (mod 7)`):
    `x = 42k + 20`, `y = n * (6k + 3)`, `z = x * y`. -/
theorem erdos_straus_mod168_eq73 {n : Nat} (hmod : n % 168 = 73) : ErdosStraus n := by
  let k := n / 168
  have hk : n = 168 * k + 73 := by omega
  let x := 42 * k + 20
  let y := (168 * k + 73) * (6 * k + 3)
  have hx : 0 < x := by omega
  have hy : 0 < y := Nat.mul_pos (by omega) (by omega)
  refine ⟨x, y, x * y, hx, hy, Nat.mul_pos hx hy, ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 145 (mod 168)` (i.e. `n ≡ 1 (mod 24)` and `n ≡ 5 (mod 7)`):
    `x = 42k + 38`, `y = x * (24k + 21)`, `z = n * (21k + 19) * (24k + 21)`. -/
theorem erdos_straus_mod168_eq145 {n : Nat} (hmod : n % 168 = 145) : ErdosStraus n := by
  let k := n / 168
  have hk : n = 168 * k + 145 := by omega
  let x := 42 * k + 38
  have hx : 0 < x := by omega
  refine ⟨x, x * (24 * k + 21), (168 * k + 145) * (21 * k + 19) * (24 * k + 21),
    hx,
    Nat.mul_pos hx (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), ?_⟩
  rw [hk]
  grind

/-- All `n ≡ 13 (mod 28)` (covers `n ≡ 1 (mod 24)` and `n ≡ 6 (mod 7)`):
    `x = 7k + 5`, `y = x * (4k + 2)`, `z = n * x * (4k + 2)`. -/
theorem erdos_straus_mod28_eq13 {n : Nat} (hmod : n % 28 = 13) : ErdosStraus n := by
  let k := n / 28
  have hk : n = 28 * k + 13 := by omega
  let x := 7 * k + 5
  have hx : 0 < x := by omega
  refine ⟨x, x * (4 * k + 2), (28 * k + 13) * x * (4 * k + 2),
    hx,
    Nat.mul_pos hx (by omega),
    Nat.mul_pos (Nat.mul_pos (by omega) hx) (by omega), ?_⟩
  rw [hk]
  grind

/-! ### Mordell's 840 Reduction Theorem (834 / 840 = 99.29% of ℕ) -/

/-- Finite CRT check for Mordell's 6 surviving residue classes mod 840. -/
private theorem mordell_840_crt {r : Nat} (hr : r < 840)
    (h24 : r % 24 = 1)
    (h5 : r % 5 = 1 ∨ r % 5 = 4)
    (h7 : r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4) :
    r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529 := by
  rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> omega

/-- Mordell's Theorem (1969): The Erdős–Straus conjecture holds for every `n ≥ 2`
    except possibly when `n % 840 ∈ {1, 121, 169, 289, 361, 529}`. -/
theorem erdos_straus_mordell_840 (n : Nat) (hn : 2 ≤ n)
    (h1 : n % 840 ≠ 1) (h2 : n % 840 ≠ 121) (h3 : n % 840 ≠ 169)
    (h4 : n % 840 ≠ 289) (h5 : n % 840 ≠ 361) (h6 : n % 840 ≠ 529) :
    ErdosStraus n := by
  by_cases h2m : n % 2 = 0
  · exact erdos_straus_even hn h2m
  by_cases h4m : n % 4 = 3
  · exact erdos_straus_mod4_eq3 h4m
  by_cases h8m : n % 8 = 5
  · exact erdos_straus_mod8_eq5 h8m
  by_cases h3m0 : n % 3 = 0
  · exact erdos_straus_mod3_eq0 (by omega) h3m0
  by_cases h3m2 : n % 3 = 2
  · exact erdos_straus_mod3_eq2 h3m2
  have h24 : n % 24 = 1 := by omega
  by_cases h5m0 : n % 5 = 0
  · exact erdos_straus_mod5_eq0 (by omega) h5m0
  by_cases h5m2 : n % 5 = 2
  · exact erdos_straus_mod120_eq97 (by omega)
  by_cases h5m3 : n % 5 = 3
  · exact erdos_straus_mod120_eq73 (by omega)
  by_cases h7m0 : n % 7 = 0
  · exact erdos_straus_mod7_eq0 (by omega) h7m0
  by_cases h7m3 : n % 7 = 3
  · exact erdos_straus_mod168_eq73 (by omega)
  by_cases h7m5 : n % 7 = 5
  · exact erdos_straus_mod168_eq145 (by omega)
  by_cases h7m6 : n % 7 = 6
  · exact erdos_straus_mod28_eq13 (by omega)
  have h5_14 : n % 5 = 1 ∨ n % 5 = 4 := by omega
  have h7_124 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
  have hr24 : (n % 840) % 24 = 1 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 840)]
    exact h24
  have hr5 : (n % 840) % 5 = 1 ∨ (n % 840) % 5 = 4 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 840)]
    exact h5_14
  have hr7 : (n % 840) % 7 = 1 ∨ (n % 840) % 7 = 2 ∨ (n % 840) % 7 = 4 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840)]
    exact h7_124
  have hcrt := mordell_840_crt (Nat.mod_lt n (by decide)) hr24 hr5 hr7
  omega

/-! ### Bounded Verification for All `2 ≤ n ≤ 1000` -/

/-- Every integer `2 ≤ n ≤ 1000` satisfies the Erdős–Straus conjecture.
    Outside Mordell's 6 hard classes mod 840, `erdos_straus_mordell_840` applies directly;
    the 7 remaining integers in `[2, 1000]` (`121, 169, 289, 361, 529, 841, 961`) are
    squares of primes already covered by the modular families. -/
theorem erdos_straus_up_to_1000 : ∀ n : Nat, 2 ≤ n → n ≤ 1000 → ErdosStraus n := by
  intro n hlo hhi
  by_cases h1 : n % 840 = 1
  · have : n = 29 * 29 := by omega
    rw [this]
    exact erdos_straus_mul (erdos_straus_mod8_eq5 (n := 29) (by decide)) (by decide)
  by_cases h2 : n % 840 = 121
  · have hcases : n = 11 * 11 ∨ n = 31 * 31 := by omega
    rcases hcases with rfl | rfl
    · exact erdos_straus_mul (erdos_straus_mod4_eq3 (n := 11) (by decide)) (by decide)
    · exact erdos_straus_mul (erdos_straus_mod4_eq3 (n := 31) (by decide)) (by decide)
  by_cases h3 : n % 840 = 169
  · have : n = 13 * 13 := by omega
    rw [this]
    exact erdos_straus_mul (erdos_straus_mod8_eq5 (n := 13) (by decide)) (by decide)
  by_cases h4 : n % 840 = 289
  · have : n = 17 * 17 := by omega
    rw [this]
    exact erdos_straus_mul (erdos_straus_mod12_eq5 (n := 17) (by decide)) (by decide)
  by_cases h5 : n % 840 = 361
  · have : n = 19 * 19 := by omega
    rw [this]
    exact erdos_straus_mul (erdos_straus_mod4_eq3 (n := 19) (by decide)) (by decide)
  by_cases h6 : n % 840 = 529
  · have : n = 23 * 23 := by omega
    rw [this]
    exact erdos_straus_mul (erdos_straus_mod4_eq3 (n := 23) (by decide)) (by decide)
  exact erdos_straus_mordell_840 n hlo h1 h2 h3 h4 h5 h6

end EuclidsMath
