# Lean 4 Formalization: Theta(n,n,n,1)

This directory contains a Lean 4 / Mathlib formalization accompanying the
paper:

> An Exact Log-Concavity Classification for Whitney Numbers of the
> Generalized Theta Family Theta(n,n,n,1).

The development proves the coefficient classification, the dual cyclic-set
model, and the transfer to the Whitney-number statement for the theta family.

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
equivalently defect `2`.

## What Is Formalized

The formalization includes:

- the coefficient model `hCoeff n d` from the paper's generating function;
- the exact defect-one and defect-two classifications;
- the synchronized-core proof for the higher-defect inequalities;
- the endpoint-atom and mixed-term arguments;
- the cyclic-set model for the dual matroid `N n`;
- flat-cyclic duality for finite matroids;
- the identification between defect counts of `N n` and `hCoeff`;
- an explicit incidence model of `Theta(n,n,n,1)`;
- the cographic characterization
  `ConnectedAfterDelete hn I <-> (N n).Indep I`.

The root module is:

```lean
import ThetaNNNOne
```

## Modeling Note

Mathlib does not currently provide a convenient graphic-matroid constructor for
this exact graph model.  Accordingly, the Lean object named `graphicTheta` is
defined as `(N n).dual`, and the connection to the explicit theta graph is
verified by the cographic deletion-connectivity theorem above.  This is the
formal bridge used for the Whitney-number statement.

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

