# Visibly Pushdown Languages in Groups: Proof of Ciobanu–Turaev Conjecture 1 (`arXiv:2604.22375`)

Mixed-origin Lean 4 (`v4.35.0` + Mathlib) formalization combining a from-scratch formalization of Alur–Madhusudan (STOC 2004) NVPA determinization (`nvpa_determinization`) and independent proofs of the Word Problem Theorem (`word_problem_vpl_card_le`, sharpened to $|G| \le |Q|$) and converse direction (`recognisable_preimage_dvpa`) from Laura Ciobanu and Daniel Turaev (*Visibly Pushdown Languages in Groups*, [arXiv:2604.22375](https://arxiv.org/abs/2604.22375), DLT 2026) with original proofs resolving Conjecture 1 (`ciobanu_turaev_conjecture_1`, `dvpa_preimage_leftTranslates_card_le`, `dvpa_preimage_recognisable_and_dfa`): in any group $G$, the subsets whose full preimage under a surjective evaluation homomorphism $\pi : \Sigma^* \to G$ is a visibly pushdown language are precisely the recognisable subsets of $G$, with sharp deterministic state bound $|\{g^{-1} S : g \in G\}| \le |Q|$.

*Priority and ancillary checks:* Novelty is stated relative to Conjecture 1 in [arXiv:2604.22375](https://arxiv.org/abs/2604.22375) and the cited references; broader priority across the wider literature is left open. An elementary cyclic sharpness check (`VplRecognisable.zmod_sharpness_calibration`) is retained as an ancillary check in `Solution` modules rather than a selected theorem in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `VplRecognisable.dvpa_preimage_leftTranslates_card_le`
- `VplRecognisable.dvpa_preimage_recognisable_and_dfa`
- `VplRecognisable.nvpa_determinization`
- `VplRecognisable.ciobanu_turaev_conjecture_1`
- `VplRecognisable.recognisable_preimage_dvpa`
- `VplRecognisable.word_problem_vpl_card_le`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- L. Ciobanu and D. Turaev, *Visibly Pushdown Languages in Groups*, [arXiv:2604.22375](https://arxiv.org/abs/2604.22375) (2026; DLT 2026), Definition 1 and Conjecture 1.
- R. Alur and P. Madhusudan, *Visibly pushdown languages*, Proc. 36th Annual ACM Symposium on Theory of Computing (STOC '04), 2004, pp. 202–211, [doi:10.1145/1007352.1007390](https://doi.org/10.1145/1007352.1007390).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
