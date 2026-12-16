# C49a: Lower Bound `C_49a > 1.571634061627` on the Erdős–Szemerédi 3-Sunflower-Free Capacity

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C49aSunflower.c49a_sunflower_lower_bound`:

$$C_{49a} := \limsup_{n \to \infty} f(n)^{1/n} > \frac{1571634061627}{10^{12}} = 1.571634061627,$$

and $(1571634061627 / 10^{12})^n < f(n)$ for all sufficiently large $n$. Only the Comparator target statement in `Challenge.lean` (never imported by `Solution.lean`) contains a placeholder `sorry`; `Solution.lean` and all imported `C49a.*` modules use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Context & Attribution

Three pairwise distinct subsets $A, B, C \subseteq [n]$ form a **$3$-sunflower** ($\Delta$-system) if $A \cap B = A \cap C = B \cap C$. Writing $f(n)$ for the maximum cardinality of a $3$-sunflower-free family $\mathcal{F} \subseteq 2^{[n]}$, constant `49a` on [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/49a.html) tracks $C_{49a} = \limsup_{n \to \infty} f(n)^{1/n}$. In the proof, we construct *strongly* $3$-sunflower-free families (`IsStrongSF`, meaning $A \cap B = A \cap C = B \cap C \implies A = B = C$), which immediately imply the ordinary $3$-sunflower-free condition (`IsThreeSunflowerFree`) in `Challenge.lean`.

- **Erdős and Szemerédi (1978)** ([doi:10.1016/0097-3165(78)90060-2](https://doi.org/10.1016/0097-3165(78)90060-2)) introduced the $3$-sunflower-free capacity problem.
- **Naslund and Sawin (2017)** ([doi:10.1017/fms.2017.12](https://doi.org/10.1017/fms.2017.12)) proved the upper bound $C_{49a} \le 3 / 2^{2/3} \approx 1.88988$.
- **Deuber, Erdős, Gunderson, Kostochka, and Meyer (1997)** ([doi:10.1006/jcta.1997.2778](https://doi.org/10.1006/jcta.1997.2778)) proved general Sperner product bounds (Lemma 3.1) and opposite-port gluing for strongly $3$-sunflower-free families (Lemma 4.4).
- **G. Du (2026, `v1` of this repository, commit `b5b9c627d75096ccbfd5288ec94977cd78437add`)** proved $C_{49a} > 1.570428740017865$ via a $26$-point opposite-port chain.
- **Manan Gupta (2026)** ([`mnn31/sunflower-49a`](https://github.com/mnn31/sunflower-49a), CC0 1.0) provided the $17$-point, $1{,}754$-set strongly $3$-sunflower-free two-port base family.
- **Will Kirschenman (2026)** ([`willk30/optimization-certificates`](https://github.com/willk30/optimization-certificates/tree/44f4759345d070c369faa4b25e743f8c84701044/c49a-sunflower-15bit), commit `44f4759345d070c369faa4b25e743f8c84701044`; `Lean/` licensed under **CC BY-NC-SA 4.0**, root repository and `Replay/` under **MIT**) constructed a $4$-state walk emitting $15$-bit words anchored on Gupta's base family, reaching spectral radius $\approx 881.52414$ ($> 1.57162506806634606505^*$). The finite-state gluing definitions and inductive walk-counting proofs in `C49a/Automaton.lean` are adapted from Kirschenman's `Lean/Walk.lean` (CC BY-NC-SA 4.0), and 8 of the 40 non-empty edge word sets match Kirschenman's `Replay/*.txt` verbatim (see [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)).

### Ten-State Automaton (`v2`)

The `v2` automaton has 10 states (`State := Fin 10`) emitting 15 bits per transition, with a symmetric allowed state-triple relation `allowed : State → State → State → Prop`. It preserves Gupta's base block on `{0, 1}` and four edges from Kirschenman's 4-state walk, modifies four edges among `{0, 1, 2, 3}`, and adds six states `{4, …, 9}` with 28 new edges (40 non-empty edges, 2,593 edge words total):

| Edge subset | Edges (count) | Word count | Provenance relative to Kirschenman 4-state (`44f47593`) |
| :--- | :--- | ---: | :--- |
| Base block `{0,1} × {0,1}` | `0→0, 0→1, 1→0, 1→1` (4) | 1,754 | Unchanged; Gupta CC0 1.0 data (`Replay/{0,1,4,5}.txt`) |
| Unchanged `{0..3}` edges | `0→2, 0→3, 2→1, 3→1` (4) | 121 | Unchanged (`Replay/{2,3,9,13}.txt`) |
| Modified `{0..3}` edges | `2→0` (83), `3→0` (139), `3→2` (41), `3→3` (2) (4) | 265 | `2→0` (+1 word), `3→0` (−1 word), `3→2` and `3→3` re-optimized |
| New edges on `{4..9}` | Transitions involving states `4..9` (28) | 453 | New in `v2` |

The $10 \times 10$ transition count matrix $M$ is:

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

**Numerical estimate vs. certified bound**: Numerical eigenvalue computation gives $\rho(M) \approx 881.599814267814$ and $\rho(M)^{1/15} \approx 1.571634061885352$. Lean does not certify this numerical spectral radius; instead, it certifies an explicit positive integer sub-eigenvector $v \in \mathbb{N}^{10}$ satisfying $P \cdot v_i \le Q \cdot (M v)_i$ for all $i \in \mathrm{Fin}\,10$ with $P = 88159981209768$ and $Q = 10^{11}$, an initialization bound $v_i \le 128026 \cdot (M^2 \cdot \mathrm{finish})_i$ (offset $K_0 = 2$), and the exact integer inequality

$$1571634061627^{15} \cdot 10^{11} < 88159981209768 \cdot (10^{12})^{15}.$$

With $C_1 = (v_0 + v_1) / 128026$, the automaton yields strongly $3$-sunflower-free families on $15(k + 2) + 2 = 15k + 32$ points of cardinality

$$f(15k + 32) \ge C_1 (P / Q)^k \qquad (k \ge 0),$$

establishing $C_{49a} > 1571634061627 / 10^{12}$ and $f(n) > (1571634061627 / 10^{12})^n$ for all sufficiently large $n$.

## Proof Architecture

The Lean development comprises 16 `.lean` files (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, and 13 modules under `C49a/`):

1. **Definitions (`Challenge.lean`, `C49a/Defs.lean`)**:
   Defines `IsThreeSunflower`, `IsThreeSunflowerFree`, `maxSunflowerFree`, `sunflowerCapacity`, and `recordBound = 1571634061627 / 10^12` (`recordBound` is the certified rational threshold proved in this package).
2. **Gluing Primitives (`C49a/Gluing.lean`)**:
   Provides `IsInterEq`, `IsStrongSF`, `card_le_maxSunflowerFree_of_equiv`, and `maxSunflowerFree_mono` (also retains the `v1` opposite-port chain definitions, unused by `v2`).
3. **15-Bit Radix Trie (`C49a/Trie15.lean`)**:
   Defines LSB-first binary tries `BitTrie`, word decoding `words`, `safe`, and `avoid`, with lemmas relating these checks to `IsStrongSF` and cross-edge compatibility.
4. **Finite-State Gluing & Asymptotics (`C49a/Automaton.lean`)**:
   Adapts Kirschenman's `Lean/Walk.lean` for inductive walk counting, proves the integer sub-eigenvector lower bound, and extends the stride-15 bounds from $15k + 32$ to all sufficiently large dimensions.
5. **Data, Sharded Edge-Triple Verification & Proof Assembly (`C49a/Data.lean`, `C49a/CheckBase.lean`, `C49a/Check0.lean`–`C49a/Check5.lean`, `C49a/Proof.lean`, `Solution.lean`)**:
   Encodes `allowedMask`, the 40 non-empty 15-bit edge tries, matrix $M$, and `subEig`. `C49a/CheckBase.lean` and `C49a/Check0.lean`–`C49a/Check5.lean` partition the 2,183 unordered compatible edge-triple `avoid` checks across 6 balanced shards verified via `decide +kernel`; `C49a/Proof.lean` checks the 40 edge tries, combines the 6 shard certificates, verifies the sub-eigenvector and rate inequalities via `decide +kernel`, and proves `c49a_sunflower_lower_bound`, which `Solution.lean` exports.

## Scope & Limitations

- The theorem gives no explicit concrete threshold $N_0$ for the asymptotic quantifier `∀ᶠ n, recordBound ^ n < maxSunflowerFree n`.
- Offline search scripts used to discover the 10-state automaton are not included.

## Building & Verification

```bash
lake exe cache get
lake build
```

`lake build` builds `Challenge`, `Solution`, and `AxiomAudit` (which uses `#guard_msgs` to verify the exact axiom set). External Comparator verification is configured in `comparator.json`.

Prepared with AI assistance (see `formalization.yaml`).

---

## License

Copyright (c) 2026 G. Du, with adapted Lean walk-gluing proofs from Will Kirschenman (CC BY-NC-SA 4.0; see [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md)). Licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
