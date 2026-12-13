# Erdős–Szemerédi 3-Sunflower-Free Capacity Lower Bound (`C_49a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing the unconditional lower bound `C49aSunflower.c49a_sunflower_lower_bound`:

$$C_{49a} = \mu_3^{\mathrm{S}} > 1.570428740017865$$

for constant `49a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/49a.html), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proofs and zero `native_decide`.

## Repository Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Complete Lean 4.36.0 formalization (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `C49a/*.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the full proof architecture, literature references, verification tactics, and scope/limitations.
- `LICENSE` — Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`).

## Building

```bash
cd lower-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
