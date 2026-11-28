# Real-Rootedness of Matroid $Z$-Polynomials for All Finite Matroids of Rank $\le 5$

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization proving that the $Z$-polynomial $Z_M(t)$ is real-rooted (all roots real and negative, hence ultra-log-concave and log-concave) for every finite matroid $M$ of rank $\le 5$. Together with the rank-$6$ non-log-concave counterexamples, this settles the exact rank threshold for both real-rootedness and log-concavity of $Z_M(t)$.

## Exported Theorems (`Challenge.lean`)

- `ZmRank5RealRoots.zPoly_u55_calibration`
- `ZmRank5RealRoots.zPoly_u57_calibration`
- `ZmRank5RealRoots.rank5_u4_le_p3`
- `ZmRank5RealRoots.zPoly_rank5_gamma2_nonneg`
- `ZmRank5RealRoots.zPoly_rank5_disc_nonneg`
- `ZmRank5RealRoots.zPoly_realRooted_of_rank_le_five`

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

- N. Proudfoot, Y. Xu, and B. Young, *The Z-polynomial of a matroid*, Electron. J. Combin. **25**(1) (2018), #P1.26, [arXiv:1706.05575](https://arxiv.org/abs/1706.05575).
- G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
