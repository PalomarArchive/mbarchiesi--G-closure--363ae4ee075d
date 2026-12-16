# The local character of G-closure for nonconvex integral functionals: Lean formalization

Lean 4 / Mathlib formalization of the paper

> M. Barchiesi, *The local character of G-closure for nonconvex integral
> functionals*, preprint (2026), <https://cvgmt.sns.it/paper/8350/>.

The repository contains the paper (the PDF posted on the preprint page, version
of 13 December 2026, and its TeX source), a report on what the Lean development
verifies, and the Lean package:

| Paper | Report on the formalization | Lean package | Statements to read |
|---|---|---|---|
| [PDF](G_closure.pdf), [TeX](G_closure.tex) | [PDF](G_closure_formal_verification.pdf), [TeX](G_closure_formal_verification.tex) | [`lean/`](lean), library `GClosure` | [`Statements.lean`](lean/Statements.lean) |

## What is formalized

[`Statements.lean`](lean/Statements.lean) imports only Mathlib. It defines the
objects of the paper and states 18 propositions in the namespace
`GClosureStatements`, whose conjunction is `MainGoal`.
[`Main.lean`](lean/Main.lean) proves

```lean
theorem GClosureMain.main_goal : GClosureStatements.MainGoal
```

from the library `GClosure`. Fifteen of the eighteen statements take no
hypothesis beyond those of the paper. The other three take one result from the
literature, H1 below, as an explicit premise.

| Paper | Name in `Statements.lean` | Assumed results in its hypotheses |
|---|---|---|
| Theorem 2.1 | `Theorem_2_1` | none |
| Corollary 2.2 | `Corollary_2_2` | none |
| Section 6, independence of `𝒢_θ(Ω)` from `Ω` | `DomainIndependence` | none |
| Theorem 1.1, inclusion `𝒢_θ(Ω) ⊆ G_θ` | `Theorem_1_1_inclusion` | none |
| Theorem 1.1, identity (6.6) `𝒢_θ(Ω) = G_θ` | `Theorem_1_1_identity` | H1 |
| Theorem 1.1, (i) ⇔ (ii) | `Theorem_1_1_local` | H1 |
| Corollary 6.3, realization on the whole cube `Q` implies `W* ∈ G_θ` | `Corollary_6_3_closure` | none |
| Corollary 6.3 (the equivalence, on `Q`) | `Corollary_6_3` | H1 |
| Corollary 7.1, (7.1) | `Corollary_7_1` | none |
| Corollary 7.2, (7.3) | `Corollary_7_2` | none |
| Theorem 1.2, frame-indifferent polyconvex `W_±` in a common class `𝓕(α,4)` and measurable 1-periodic `χ` with fractions `1/2` | `Theorem_1_2_constituents` | none |
| Theorem 1.2, `f_hom(0) = 0` | `Theorem_1_2_hom_zero` | none |
| Theorem 1.2, attainment of the minimum `δ_L` in (8.5) | `Theorem_1_2_attained` | none |
| Theorem 1.2, right inequalities of (1.3), `δ_L ≤ c_L(f,0) ≤ C dist(√2 L, ℤ)² / L²` and `c_L(f,0) ≤ C / L²` | `Theorem_1_2_upper` | none |
| Theorem 1.2, left inequality of (1.3), `c dist(√2 L, ℤ)² / L² ≤ δ_L` | `Theorem_1_2_lower` | none |
| Theorem 1.2, `0 < δ_L < ∞` for every `L ≥ 1` | `Theorem_1_2_positive` | none |
| Theorem 1.2, `δ_L ≤ c_L(f,ξ)` and `δ_L ≤ 𝒬[c_L(f,·)](ξ)` for all `L ≥ 1` and all `ξ`, and `0 < min_{1≤j≤J} δ_j ≤ 𝒬[b_J](0)` for all `J ≥ 1` | `Theorem_1_2_envelope` | none |
| Corollary 8.4, `c/J⁴ ≤ 𝒬[b_J](0) ≤ b_J(0) ≤ C/J⁴` for every `J ≥ 1` | `Corollary_8_4` | none |

The [README of the Lean package](lean/README.md) explains the conventions of
the formalization, where the formal proofs differ from the paper, and the
status of each numbered result of the paper. The report covers the same
ground in mathematical language.

### External input

H1, `LocalizedGammaCompactnessStrong`, is localized Γ-compactness with strong
recovery: on a bounded open set `Ω`, every sequence of the class has a
subsequence that Γ-converges on every open subset of `Ω` to one integral
functional of the class, with recovery sequences converging strongly in `Lᵖ`.
The paper cites Braides–Defranceschi, Theorem 12.5, and Braides (2006),
Theorem 4.2, for compactness and integral representation, and discusses the
strong recovery in Section 2. It appears as an explicit hypothesis in the Lean signatures of
`Theorem_1_1_identity`, `Theorem_1_1_local` and `Corollary_6_3`, never as an
axiom. The inclusion `𝒢_θ(Ω) ⊆ G_θ` and the implication (i) ⇒ (ii) of
Theorem 1.1 are proved without it.

The report names nine auxiliary results H1–H9 that an earlier version of the
package assumed. All except H1 are now settled in Lean: H3–H7 and H9 are
proved, H2 is derived from H1, and the proof of Corollaries 7.1 and 7.2 no
longer needs H8.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), clone this repository and
run

```sh
cd lean
lake exe cache get        # precompiled Mathlib
lake build
lake env lean --stdin <<'LEAN'
import Main
#print axioms GClosureMain.main_goal
LEAN
```

The last command should print
`'GClosureMain.main_goal' depends on axioms: [propext, Classical.choice, Quot.sound]`.
Mathlib takes several GB of disk space. The section
[Build and checks](lean/README.md#build-and-checks) of the package README
lists the further checks: the axioms behind each auxiliary result, the
propositions to print and compare with the paper, and a scan of the sources
whose only expected matches are ten documented `set_option` lines.

To trust a result one needs to read `Statements.lean` and the statement of
`main_goal` in `Main.lean`. The Lean kernel checks the proof. An export of
`main_goal` and its dependencies was also replayed in the independent checker
Nanoda, which accepted it with the same three axioms; the report describes
that check and its scope. The workflow in `.github/workflows/ci.yml` runs the
source scan, the build, the axiom check and the regression tests of the
single-file verifier `lean/verify.sh`.

For the [Palomar registry](https://palomar-registry.org/),
[`Challenge.lean`](lean/Challenge.lean) repeats the definitions of
`Statements.lean` verbatim and states the eighteen propositions and `MainGoal`
as theorems with `sorry` in place of the proofs, and
[`Solution.lean`](lean/Solution.lean) proves them from `Main.lean`. On Linux
with `bubblewrap` installed, `lean/scripts/verify-comparator.sh` runs
`lake comparator` on the pair, as configured in
[`comparator.json`](lean/comparator.json): it checks that the statements agree
and that no axiom beyond the three above is used, and replays the proofs in the
independent kernels shipped with the toolchain. The workflow runs this check
too. [`formalization.yaml`](lean/formalization.yaml) holds the metadata of the
formalization.

## Toolchain

Lean `v4.35.0-rc2` and Mathlib `v4.35.0-rc2` (commit `0653561`), pinned in
`lean/lean-toolchain` and `lean/lake-manifest.json`. Mathlib is the only direct
dependency. The package has 154 Lean files and about 44,700 lines.

## Repository layout

```text
G_closure.pdf                       the paper
G_closure.tex
G_closure_formal_verification.pdf   report on the formalization
G_closure_formal_verification.tex
lean/                               Lake package
├── Statements.lean                 definitions and the 18 statements (imports Mathlib only)
├── Main.lean                       proof of main_goal
├── Challenge.lean, Solution.lean   the statements and their proofs, for the comparator
├── comparator.json                 configuration of the comparator check
├── formalization.yaml              metadata of the formalization
├── GClosure.lean, GClosure/        the library
├── verify.sh, tests/               single-file verifier and its regression tests
├── scripts/verify-comparator.sh    runs lake comparator on Challenge and Solution
└── README.md                       guide to the statements and proofs
.github/                            continuous integration
```

## Use of AI

The Lean code was written by AI agents. Marco Barchiesi checked the
correspondence with the paper, reviewing the definitions and the precise
hypotheses of the formal statements.

- Claude Fable 5.2 (Anthropic), with Claude Opus 5.5 subagents, produced the
  original plan, statements, proofs and checks. Claude Opus 5.5 reviewed the
  plan, GPT-6.3 Astra reviewed the statements before the proofs, and three
  GPT-6.3 Astra readers compared the package with the paper after the proofs.
- A subsequent audit involved two GPT-6.3 Astra Ultra and ten GPT-6.2 Sol Max
  reviewers, and an Astra reviewer proposed the finite-cover argument for
  Section 7. Codex formalized that argument and the proof of Corollary 8.4
  and, working with GPT-6.2 Sol and GPT-6.2 Sol Max agents, the auxiliary
  results H2–H7 and H9. Gemini 4 Neon High and Gemini 4 Carbon High reviewed
  the proof strategies.

The section [Who did what](lean/README.md#who-did-what) of the package README
and the section "Contributors and sources of the Lean code" of the report give
the details. The role of AI in the mathematics is described in the paper
itself. The correctness of the proofs is checked by the Lean kernel.

## License and attribution

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE)
and [`NOTICE`](NOTICE). Some modules are adapted from RiemannDynamics
(Will (Ziang) Li), EllipticPDE (Alejandro Soto Franco), the Carleson project,
and CoarseGraining and AVAnomalousDiffusion (Scott Armstrong), all under the
Apache License 2.0. The adapted files say so in their headers, and `NOTICE`
lists them.

## Citation

```bibtex
@misc{Barchiesi2026GClosure,
  author = {Barchiesi, Marco},
  title  = {The local character of {$G$}-closure for nonconvex integral functionals},
  year   = {2026},
  note   = {Preprint},
  url    = {https://cvgmt.sns.it/paper/8350/}
}
```

The same reference is in [`CITATION.cff`](CITATION.cff).
