# Erdős–Szemerédi 3-Sunflower-Free Capacity Lower Bound (`C_49a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of `C49aSunflower.c49a_sunflower_lower_bound`:

$$C_{49a} = \mu_3^{\mathrm{S}} > \frac{1571634061627}{10^{12}} = 1.571634061627$$

for constant `49a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/49a.html).

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `C49a/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the proof architecture, literature attribution, and scope.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
