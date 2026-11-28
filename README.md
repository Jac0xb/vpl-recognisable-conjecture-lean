# Proof of Ciobanu–Turaev Conjecture 1 on Recognisable Visibly Pushdown Languages

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving Conjecture 1 of Laura Ciobanu and Vladimir Turaev ([arXiv:2604.22375](https://arxiv.org/abs/2604.22375), DLT 2026), characterizing recognisable visibly pushdown languages via a self-contained Alur–Madhusudan determinization construction and finite-map eventual periodicity.

## Exported Theorems (`Challenge.lean`)

- `VplRecognisable.dvpa_preimage_leftTranslates_card_le`
- `VplRecognisable.dvpa_preimage_recognisable_and_dfa`
- `VplRecognisable.nvpa_determinization`
- `VplRecognisable.ciobanu_turaev_conjecture_1`
- `VplRecognisable.recognisable_preimage_dvpa`
- `VplRecognisable.word_problem_vpl_card_le`
- `VplRecognisable.zmod_sharpness_calibration`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Build:** `lake build` succeeds cleanly (1,178 jobs, `0` errors, `0` warnings outside `Challenge.lean`).
- **Multi-Kernel Verification:** Verified by `lake comparator --config comparator.json --paranoid` across all 6 independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) (`lean4lean` / `con-leche` / `con-ron`: `7,525 / 7,528` declarations).
- **Axiom Hygiene:** `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `set_option`, and all exported theorems depend strictly on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- L. Ciobanu and V. Turaev, *Recognisable visibly pushdown languages*, [arXiv:2604.22375](https://arxiv.org/abs/2604.22375) (2026), Conjecture 1.
- R. Alur and P. Madhusudan, *Visibly pushdown languages*, STOC 2004 / J. ACM **56** (2009).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
