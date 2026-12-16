# C49a: Lower Bound `C_49a > 1.571634061627` on the Erdős–Szemerédi 3-Sunflower-Free Capacity

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C49aSunflower.c49a_sunflower_lower_bound`:

$$C_{49a} := \mu_3^{\mathrm{S}} := \limsup_{n \to \infty} f(n)^{1/n} > \frac{1571634061627}{10^{12}} = 1.571634061627,$$

together with eventual finite-dimensional exceedance $(1571634061627 / 10^{12})^n < f(n)$ for all sufficiently large $n$. `Solution.lean` and all imported `C49a.*` modules contain `0` `sorry`s and use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `Challenge.lean` carries `1` placeholder `sorry` for Comparator checking and is never imported by `Solution.lean`. The directory includes `comparator.json` and `AxiomAudit.lean` for Comparator and `#print axioms` verification.

## Mathematical Context & Attribution

Three pairwise distinct subsets $A, B, C \subseteq [n]$ form a **$3$-sunflower** ($\Delta$-system) if $A \cap B = A \cap C = B \cap C$. Writing $f(n)$ for the maximum cardinality of a $3$-sunflower-free family $\mathcal{F} \subseteq 2^{[n]}$, constant `49a` on [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/49a.html) tracks $C_{49a} = \limsup_{n \to \infty} f(n)^{1/n}$.

- **Erdős and Szemerédi (1978)** ([doi:10.1016/0097-3165(78)90060-2](https://doi.org/10.1016/0097-3165(78)90060-2)) introduced the $3$-sunflower-free capacity problem.
- **Naslund and Sawin (2017)** ([doi:10.1017/fms.2017.12](https://doi.org/10.1017/fms.2017.12)) proved the upper bound $C_{49a} \le 3 / 2^{2/3} \approx 1.88988$.
- **Deuber, Erdős, Gunderson, Kostochka, and Meyer (1997)** ([doi:10.1006/jcta.1997.2778](https://doi.org/10.1006/jcta.1997.2778), Lemmas 3.1 and 4.4) introduced opposite-port gluing for Sperner strongly $3$-sunflower-free families.
- **G. Du (2026, `v1` of this repository)** proved $C_{49a} > 1.570428740017865$ via a $26$-point opposite-port chain.
- **Manan Gupta (2026)** (`mnn31/sunflower-49a`, CC0 1.0 set data) and **Will Kirschenman (2026)** (`willk30/optimization-certificates`, commit `44f4759345d070c369faa4b25e743f8c84701044`, MIT License) constructed a $4$-state, $15$-bit finite-state walk anchored on a $17$-point, $1{,}754$-set strongly $3$-sunflower-free two-port base block, reaching spectral radius $\approx 881.52414$ ($> 1.57162506806634606505*$). No source code from `willk30/optimization-certificates` is copied here; this formalization adapts the finite-state $15$-bit walk construction mathematically and reuses Manan Gupta's public-domain (CC0 1.0) $17$-point base set data on states $\{0, 1\}$.

### Improvement in `v2`

This `v2` formalization builds a **$10$-state, $15$-bit finite-state strongly $3$-sunflower-free automaton** (`State := Fin 10`) anchored on the same $17$-point, $1{,}754$-set base block on states $\{0, 1\}$, refining states $\{2, 3\}$ and adding six auxiliary states $\{4, 5, 6, 7, 8, 9\}$ with a symmetric allowed state-triple relation `allowed : State → State → State → Prop`. The $10 \times 10$ transition count matrix $M$ is:

```
  [562, 324,  12,  10,  11,   3,   1,   2,   0,   0]
  [507, 361,   0,   0,   0,   0,   0,   0,   0,   0]
  [ 83,  35,   0,   0,   0,   0,   0,   0,   0,   0]
  [139,  64,  41,   2,  19,  14,   0,   7,   1,   1]
  [  2,   4,   0,   0,   0,   0,   0,   0,   0,   0]
  [  9,   0,   0,   0,   0,   0,   0,   0,   0,   0]
  [  4,   2,  15,   0,  24,  20,   2,  18,   0,   0]
  [  0,   1,   0,   0,   0,   0,   0,   0,   0,   0]
  [  0,   1, 146,   0,  34,  44,   4,  50,   0,   6]
  [  0,   0,   0,   0,   8,   0,   0,   0,   0,   0]
```

The spectral radius of $M$ is $\rho(M) \approx 881.599814267814$, giving limiting rate $\rho(M)^{1/15} \approx 1.571634061885351$. Using an explicit positive integer sub-eigenvector $v \in \mathbb{N}^{10}$ satisfying $P \cdot v_i \le Q \cdot (M v)_i$ for all $i \in \mathrm{Fin}\, 10$ with $P = 88159981209768$ and $Q = 10^{11}$, together with $v_i \le 128026 \cdot (M^2 \cdot \mathrm{finish})_i$ and the exact integer inequality

$$1571634061627^{15} \cdot 10^{11} < 88159981209768 \cdot (10^{12})^{15},$$

the automaton yields strongly $3$-sunflower-free families on $15 k + 2$ points of cardinality $\ge C_1 (P / Q)^k$, proving $C_{49a} > 1.571634061627$ and eventual exceedance $(1.571634061627)^n < f(n)$.

## Proof Architecture

The Lean development spans 9 `.lean` files (6 proof modules under `C49a/`, plus `Solution.lean`, `Challenge.lean`, and `AxiomAudit.lean`; `Solution.lean` imports `C49a.Proof` and never imports `Challenge.lean`):

1. **Canonical Definitions (`Challenge.lean`, `C49a/Defs.lean`)**:
   Defines `C49aSunflower.IsThreeSunflower`, `C49aSunflower.IsThreeSunflowerFree`, `C49aSunflower.maxSunflowerFree`, `C49aSunflower.sunflowerCapacity`, and `C49aSunflower.recordBound = 1571634061627 / 10^12`.
2. **General Gluing Primitives (`C49a/Gluing.lean`)**:
   Provides `IsInterEq`, `IsStrongSF`, `card_le_maxSunflowerFree_of_equiv`, and monotonicity `maxSunflowerFree_mono`.
3. **15-Bit Radix Trie & Soundness (`C49a/Trie15.lean`)**:
   Defines LSB-first binary tries `BitTrie`, exact word decoding `words`, `safe` (strong $3$-sunflower-freeness of a single edge trie), and `avoid` (absence of compatible triples across three tries), with kernel-checked soundness theorems `safe_sound`, `avoid_sound`, `card_words`, and `compat_of_interEq`.
4. **Finite-State Gluing & Asymptotics (`C49a/Automaton.lean`)**:
   Proves inductive `Layer`/`Strong` preservation (`walks`), the integer sub-eigenvector lower bound (`count_subeig_lower`), and stride-$15$ capacity + eventual-exceedance transfer (`stride15_asymptotics`).
5. **Automaton Data & Kernel Certificates (`C49a/Data.lean`, `C49a/Proof.lean`, `Solution.lean`)**:
   Encodes the $10$-state `allowedMask`, all $40$ non-empty $15$-bit edge tries, matrix $M$, and sub-eigenvector `subEig`. `C49a.Proof` verifies `clean_edges`, `sizes_eq`, `allowed_diag`, symmetry, the $6$-fold symmetrized compatibility check `checkOrdered_ok` ($2{,}183$ non-empty trie `avoid` checks), `perron_step_ok`, `init_cover_ok`, and `rate_ineq_ok` via `decide +kernel`, concluding `C49aSunflower.c49a_sunflower_lower_bound`.

## Scope & Limitations

- The formalization is currently unreviewed by an independent third party.
- Only the strict asymptotic lower bound `recordBound < sunflowerCapacity` and eventual exceedance `∀ᶠ n, recordBound ^ n < maxSunflowerFree n` are exported in `Challenge.lean`; no concrete minimal threshold $N_0$ is exported.

## Building

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
