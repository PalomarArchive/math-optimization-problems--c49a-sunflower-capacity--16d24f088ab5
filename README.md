# Erdős–Szemerédi 3-Sunflower-Free Capacity Lower Bound (`C_49a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving:

$$C_{49a} = \limsup_{n \to \infty} f(n)^{1/n} > \frac{1571634061627}{10^{12}} = 1.571634061627$$

and $(1571634061627 / 10^{12})^n < f(n)$ for all sufficiently large $n$, for constant `49a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/49a.html).

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Lean project, certificate data, and proof documentation.
- [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) — Upstream attribution, adaptation chain, and reproduced license notices (CC BY-NC-SA 4.0, MIT, CC0 1.0).
- [`LICENSE`](LICENSE) — License text (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

Prepared with AI assistance (see [`lower-bound-lean/formalization.yaml`](lower-bound-lean/formalization.yaml)).

---

## License

Copyright (c) 2026 G. Du, with adapted Lean walk-gluing proofs from Will Kirschenman (CC BY-NC-SA 4.0; see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)). Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International; non-commercial and share-alike terms apply to adapted/original repository materials, while upstream MIT and CC0 1.0 notices are preserved in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)).
