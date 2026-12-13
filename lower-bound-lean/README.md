# C49a: Lower Bound `C_49a > 1.570428740017865` on the Erdős–Szemerédi 3-Sunflower-Free Capacity

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `C49aSunflower.c49a_sunflower_lower_bound`: the Erdős–Szemerédi 3-sunflower-free capacity satisfies $C_{49a} > 1.570428740017865$. All constructions and kernel checks use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Comparison with Prior Literature

Three pairwise distinct subsets $A, B, C \subseteq [n]$ form a **$3$-sunflower** ($\Delta$-system) if all three pairwise intersections coincide: $A \cap B = A \cap C = B \cap C$. Writing $f(n)$ for the maximum cardinality of a $3$-sunflower-free family $\mathcal{F} \subseteq 2^{[n]}$, the Erdős–Szemerédi $3$-sunflower-free capacity tracked as constant `49a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/49a.html) is

$$C_{49a} := \mu_3^{\mathrm{S}} := \limsup_{n \to \infty} f(n)^{1/n}.$$

- **Erdős and Szemerédi (1978)** ([doi:10.1016/0097-3165(78)90060-2](https://doi.org/10.1016/0097-3165(78)90060-2)) introduced the $3$-sunflower-free capacity problem.
- **Naslund and Sawin (2017)** (`[NS2017]`, [doi:10.1017/fms.2017.12](https://doi.org/10.1017/fms.2017.12)) proved the upper bound $C_{49a} \le 3 / 2^{2/3} \approx 1.88988$.
- **Deuber, Erdős, Gunderson, Kostochka, and Meyer (1997)** (`[DEGKM1997]`, [doi:10.1006/jcta.1997.2778](https://doi.org/10.1006/jcta.1997.2778), Lemmas 3.1 and 4.4) introduced opposite-port gluing for Sperner strongly $3$-sunflower-free families (yielding $> 1.551$).
- **2026 transfer-matrix and pendant-gluing lower bounds** on `constants/49a.md` (an asterisk `*` indicates the catalog's current verification status on `teorth/optimizationproblems`): **IRSI (2026)** (`[IRSI2026]`) replaced the DEGKM averaging step with exact $2 \times 2$ transfer-matrix counting of opposite-port chains ($\ge 1.5647730$); `[Cla2026]` (`joshua17-create/sunflower-lower-bound`, October 2026) introduced the 10-point $K_5$-edge family $F$ ($75$ sets) and the 11-point, 121-set pairwise-intersecting quadratic-residue family $H$ on $\mathbb{Z}/11\mathbb{Z}$; **Sylla (2026)** (`[Syl2026]`) and **Koshta (2026)** (`[Kos2026]`, $\ge 1.5678599^*$) developed the two-pendant augmented base-family design; **Pinho (2026)** (`[Pin2026]`) reached $C_{49a} \ge 1.5678643$; and the 54-point two-block join lineage of **Tilley (2026)** (`[Til2026]`, $\ge 1.567866388204975^*$), **Röhrig (2026)** (`[R2026e]`, $> 1.567868436047630^*$), **Sparks (2026)** (`[SparksC492026]`, $> 1.5678684781350837082^*$), and **Kawane (2026)** (`[KawaneC492026]`, [doi:10.5281/zenodo.25132853](https://doi.org/10.5281/zenodo.25132853), $> 1.5678696358162856844^*$) further enlarged the 54-point block. Subsequent to this 105,476-set block (`[DuC492026]`), **Fultz (2026)** (`[FultzC492026]`, `> 1.570435863839853*`) adjoined 10 additional sets to the same 26-point block to obtain a 105,486-set family.

Adapting the `[DEGKM1997]` opposite-port gluing framework, the exact $2 \times 2$ transfer-matrix chain count of `[IRSI2026]`, and the 11-point quadratic-residue pendant family $H$ of `[Cla2026]` in a two-pendant augmented architecture (adapting `[Kos2026]`), this formalization replaces the 10-point host $F$ with a newly discovered denser **$8$-point, $27$-set hemi-icosahedral host $X$** and **two groups of $6$ empty-pendant host-mask entries** $E_1 = \{94, 110, 214, 234, 242, 252\}$ and $E_2 = \{109, 117, 173, 185, 241, 252\}$ (with host mask $252$ shared by both groups, having both pendant bits empty); paired with the corresponding $H$-fibers, $E_1$ and $E_2$ each generate $305$ final sets ($610$ sets in total), which are adjoined to the $104{,}866$-set main family to yield $105{,}476$ sets. Because the smaller $8$-point host lowers the chain stride from $26$ (or $52$) to $24$ coordinates per glued block while preserving a large Perron eigenvalue, the resulting **$26$-point, $105{,}476$-set** Sperner strongly $3$-sunflower-free two-port block achieves a per-coordinate growth rate $\rho(M)^{1/24} \approx 1.57042874$ (improving `[KawaneC492026]` by $\approx +0.00256$, and subsequently refined by `[FultzC492026]` to $> 1.570435863839853^*$), with port-count matrix $N$ and opposite-port transfer matrix $M$:

$$N = \begin{pmatrix} 16008 & 26417 \\ 26417 & 36634 \end{pmatrix}, \qquad M = \begin{pmatrix} 26417 & 16008 \\ 36634 & 26417 \end{pmatrix},$$

and proves unconditionally in Lean 4.36.0:

$$C_{49a} \ge \rho(M)^{1/24} = \left(26417 + \sqrt{586437072}\right)^{1/24} > \frac{1570428740017865}{10^{15}} \approx 1.57042874,$$

together with the eventual finite-dimensional inequality $(1570428740017865 / 10^{15})^n < f(n)$ for all sufficiently large $n$.

## Proof Architecture

The Lean project spans 8 `.lean` files (`Solution.lean` imports `C49a.Defs`, `C49a.Block26`, and `C49a.Asymptotics`, never `Challenge.lean`; `AxiomAudit.lean` verifies standard-axiom usage) in five stages:

1. **Canonical Definitions (`Challenge.lean`, `C49a.Defs`)**:
   Defines `IsThreeSunflower`, `IsThreeSunflowerFree`, `maxSunflowerFree`, `sunflowerCapacity`, `transferPerronRoot`, and `recordBound = 1570428740017865 / 10^15`.
2. **Bitmask Kernel Certificates (`C49a.CoreMasks`)**:
   Verifies in pure Lean `Init` (no Mathlib imports) the individual Sperner and strongly $3$-sunflower-free properties of the $8$-point, $27$-set hemi-icosahedral host family $X$, the $11$-point, $121$-set pairwise-intersecting quadratic-residue family $H$ on $\mathbb{Z}/11\mathbb{Z}$, and the two $6$-entry empty-pendant host-mask sets $E_1, E_2$ (which generate $305 + 305 = 610$ final sets over the $H$-fibers), together with specific bitmask checks against projected host masks.
3. **26-Point Two-Port Block (`C49a.Block26`)**:
   Glues two copies of $H$ onto the two pendant coordinates of $X$ and adjoins $E_1, E_2$ on `Block26Dom = Fin 6 ⊕ (Fin 10 ⊕ Fin 10)` to construct `block26` ($105{,}476$ sets), combines the `CoreMasks` certificates with opposite-port and disjoint pendant-coordinate intersection lemmas to prove that the assembled family `block26` is Sperner and strongly $3$-sunflower-free, and certifies its exact port counts `block26_port_00 = 16008`, `block26_port_01 = 26417`, `block26_port_10 = 26417`, and `block26_port_11 = 36634`.
4. **Opposite-Port Gluing Chains (`C49a.Gluing`)**:
   Proves the Deuber–Erdős–Gunderson–Kostochka–Meyer opposite-port gluing theorem in Lean and builds arbitrarily long $3$-sunflower-free chains on $24(k + 1) + 2$ vertices governed by the transfer matrix $M$ (`chainVec_sum_le_maxSunflowerFree`).
5. **Perron–Frobenius Spectral Asymptotics (`C49a.Asymptotics`, `Solution`)**:
   Constructs the positive Perron eigenvector $w = (b, \rho - a)$ of $M$, extends to all dimensions $n \ge 26$ by monotonicity of `maxSunflowerFree`, proves `transferPerronRoot ^ (1 / 24) ≤ sunflowerCapacity`, bounds `recordBound ^ 24` above by an intermediate rational via repeated squaring and multiplication, and checks a squared inequality against the discriminant with `norm_num` to place the intermediate rational strictly below `transferPerronRoot`, concluding `recordBound < sunflowerCapacity` and eventual exceedance `recordBound ^ n < maxSunflowerFree n` (`C49aSunflower.c49a_sunflower_lower_bound`).

### Arithmetic and Tactics

Finite bitmask validity checks on $X$, $H$, $E_1$, $E_2$ and the 26-point port counts are verified inside the Lean 4.36.0 kernel using `decide +kernel` and `decide` (without `native_decide`); the repeated-squaring 24th-power bound, discriminant comparison against `transferPerronRoot`, gluing, and Perron–Frobenius asymptotic proofs use `norm_num`, `simp`, `omega`, `ring`, `linarith`, `nlinarith`, `positivity`, and `field_simp`.

## Scope & Limitations

- The proof holds unconditionally under standard Lean 4 foundations (`propext`, `Classical.choice`, `Quot.sound`). Offline discovery of the hemi-icosahedral host $X$ and empty-pendant augmentation sets $E_1, E_2$ lies outside Lean; every combinatorial condition and asymptotic inequality is checked inside Lean 4.36.0.
- The bound $C_{49a} > 1.570428740017865$ remains below the Naslund–Sawin upper bound $3 / 2^{2/3} \approx 1.88988$ and does not determine the exact value of $C_{49a}$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
