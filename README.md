# Lean 4 Formalization: `Theta(n,n,n,1)`

This repository contains the Lean 4 / Mathlib formalization accompanying the
paper:

> Jianqiu Zheng, *An Exact Log-Concavity Classification for the Whitney Numbers
> of the Second Kind of the Generalized Theta Graph Family*
> `Theta(n,n,n,1)`.

The development proves the coefficient classification, the model in terms of
cyclic sets in the dual matroid, and the correspondence with the Whitney
numbers of the second kind for the theta family.

## Main Result

The final public theorem is:

```lean
ThetaNNNOne.DualModel.graphicTheta_logConcavity_classification
```

It states that, for `n >= 1`, the Whitney numbers of the second kind of the
formalized `Theta(n,n,n,1)` model are log-concave at every positive interior
rank if and only if `n <= 25`.

The corresponding unique-failure theorem is:

```lean
ThetaNNNOne.DualModel.graphicTheta_unique_failure
```

For `n >= 26`, it identifies the unique failure at Whitney rank `3*n - 4`,
equivalently at nullity `2` on the dual side.

## What Is Formalized

The formalization includes:

- the coefficient model `hCoeff n d` from the paper's nullity generating
  function;
- the exact classifications for the cases `d = 1` and `d = 2`;
- the synchronized core-pair proof for the inequalities with `d >= 3`;
- the stability argument after restoring the boundary terms;
- the mixed-term inequality `Delta_d^mix >= 0`;
- the model in terms of cyclic sets in the dual matroid `N n`;
- flat--cyclic duality for finite matroids;
- the identification between nullity counts of `N n` and `hCoeff`;
- an explicit incidence model of `Theta(n,n,n,1)`;
- the cographic characterization
  `ConnectedAfterDelete hn I <-> (N n).Indep I`.

The root module is:

```lean
import ThetaNNNOne
```

## Paper-to-Lean Guide

The table below maps the current paper terminology to public Lean entry points
or source files.  Some theorem identifiers still contain earlier internal names
such as `defect` or `cross`; these are kept as stable code identifiers, while
the reader-facing terminology follows the paper.

| Paper component | Lean theorem or file |
| --- | --- |
| Main Whitney number classification, Theorem 1 | `ThetaNNNOne.DualModel.graphicTheta_logConcavity_classification` |
| Unique failure for `n >= 26` at rank `3*n - 4` | `ThetaNNNOne.DualModel.graphicTheta_unique_failure` |
| Coefficient-level classification for `h_d` | `ThetaNNNOne.coefficient_logConcavity_classification` |
| Unique coefficient-level failure at nullity `d = 2` | `ThetaNNNOne.hCoeff_unique_failure` |
| Case `d = 1` inequality | `ThetaNNNOne.logConcave_hCoeff_one` |
| Case `d = 2` threshold | `ThetaNNNOne.defect_two_nonneg_iff` |
| Coefficient log-concavity for `d >= 3` | `ThetaNNNOne.logConcave_hCoeff_of_three_le` |
| Individual log-concavity differences for the two summands | `ThetaNNNOne.pure_gap_A`, `ThetaNNNOne.pure_gap_B` |
| Synchronized core pair `U ~ V` | `ThetaNNNOne.synchronized_core_all` |
| Stability after restoring boundary terms, `R ~p T` | `ThetaNNNOne.partiallySynchronized_R_T` |
| Mixed-term inequality `Delta_d^mix >= 0` | `ThetaNNNOne.cross_nonneg` |
| Flat--cyclic duality | `ThetaNNNOne.FlatCyclic.whitneySecond_eq_defectCount` |
| Model in terms of cyclic sets in the dual matroid | `ThetaNNNOne.defectMatchesCoeff_holds` |
| Correspondence with Whitney numbers | `ThetaNNNOne.whitney_logConcavity_classification` |
| Identification for the concrete `Theta(n,n,n,1)` model | `ThetaNNNOne.whitney_graphicTheta_eq_whitneyNDual`, `ThetaNNNOne.whitneyIdentifies_graphicTheta` |
| Cographic bridge for the explicit theta incidence model | `ThetaNNNOne.connectedAfterDelete_iff_N_indep` |

For a quick audit, start from
`ThetaNNNOne.DualModel.graphicTheta_logConcavity_classification` and follow the
imports backwards through `ThetaNNNOne.lean`.

## Modeling Note

Mathlib does not currently provide a convenient graphic-matroid constructor for
this exact graph model.  Accordingly, the Lean object named `graphicTheta` is
defined as `(N n).dual`, and the connection to the explicit theta graph is
verified by the cographic deletion-connectivity theorem above.  This is the
formal bridge used for the Whitney number statement.

## Build

The project uses Lean 4.31.0 and Mathlib `v4.31.0`.

From this directory, run:

```powershell
lake exe cache get
lake build ThetaNNNOne
```

The full root import can also be checked with:

```powershell
lake build
```

## Audit Notes

The source files in `ThetaNNNOne/` contain no `sorry` or custom axioms.  Some
finite low-degree and small-parameter arithmetic checks use `native_decide`;
therefore the printed axiom dependencies for the final theorem include Lean's
standard axioms together with native-decision certificates.  These checks are
finite concrete computations over natural numbers.

The generated `.lake/` directory is a local build artifact and should not be
committed.

## Citation and License

Citation metadata is provided in `CITATION.cff`.  The Lean code is released
under the MIT License; see `LICENSE`.
