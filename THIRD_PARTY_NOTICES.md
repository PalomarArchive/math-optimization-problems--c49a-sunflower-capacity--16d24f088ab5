# Third-Party Notices and Attribution

This repository (`c49a-sunflower-capacity`) is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International), Copyright (c) 2026 G. Du, with adapted portions noted below.

## 1. Adapted Finite-State Walk Proofs and Shared Edge Data (CC BY-NC-SA 4.0 / MIT)

- **Author**: Will Kirschenman
- **Source**: [`willk30/optimization-certificates`](https://github.com/willk30/optimization-certificates/tree/44f4759345d070c369faa4b25e743f8c84701044/c49a-sunflower-15bit), commit `44f4759345d070c369faa4b25e743f8c84701044` (`c49a-sunflower-15bit/`)
- **Upstream Licenses**:
  - `c49a-sunflower-15bit/Lean/` (`Lean/Walk.lean`, etc.): **CC BY-NC-SA 4.0** (matching this repository's license).
  - Repository root `LICENSE` and `c49a-sunflower-15bit/Replay/`: **MIT License** (no `Replay/` source code is copied in this repository).
- **Adapted Lean Code**:
  - `lower-bound-lean/C49a/Automaton.lean` (lines 14–105, definitions and lemmas `Rel3`, `Fam`, `Edges`, `Strong`, `Layer`, `split_disjSum`, `choices`, `emit`, `prepend`, `recover`, `prepend_strong`, `prepend_card`, `count`, `walks`) is adapted from `c49a-sunflower-15bit/Lean/Walk.lean` (renamed `split` to `split_disjSum` and ported to Lean 4.36.0 `module` syntax).
  - Additions in `lower-bound-lean/C49a/Automaton.lean` include the integer sub-eigenvector lower bound (`count_subeig_lower`) and stride-15 asymptotic transfer (`stride15_asymptotics`) for the 10-state automaton.
- **Shared Edge Word Data (`lower-bound-lean/C49a/Data.lean`)**:
  - Among the 40 non-empty 15-bit edge tries (2,593 edge words total), 8 edges match `c49a-sunflower-15bit/Replay/*.txt` verbatim (1,875 words total):
    - Four `{0, 1}` base edges (`0 -> 0`, `0 -> 1`, `1 -> 0`, `1 -> 1`; 1,754 words, originating from Manan Gupta's CC0 1.0 data below), matching `Replay/{0,1,4,5}.txt`.
    - Four non-base edges (`0 -> 2` [12 words], `0 -> 3` [10 words], `2 -> 1` [35 words], `3 -> 1` [64 words]; 121 words total), matching `Replay/{2,3,9,13}.txt`.
  - Four edges among `{0, 1, 2, 3}` are modified (`2 -> 0`: 82 to 83 words; `3 -> 0`: 140 to 139 words; `3 -> 2`: 41 re-optimized words; `3 -> 3`: 2 re-optimized words; 265 words total), and 28 new edges (453 words total) connect the six added states `{4, 5, 6, 7, 8, 9}`.

## 2. Base 17-Point Strongly 3-Sunflower-Free Family (CC0 1.0)

- **Author**: Manan Gupta
- **Source**: [`mnn31/sunflower-49a`](https://github.com/mnn31/sunflower-49a)
- **License**: **CC0 1.0 Universal** (Public Domain Dedication)
- **Usage**: The 17-point, 1,754-set two-port strongly 3-sunflower-free base block is encoded as the four `{0, 1} x {0, 1}` 15-bit edge tries (`0 -> 0`, `0 -> 1`, `1 -> 0`, `1 -> 1`) in `lower-bound-lean/C49a/Data.lean`.
