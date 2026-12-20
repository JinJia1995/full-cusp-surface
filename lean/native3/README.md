# Uniform local existence in three dimensions

[Theorem 1.1](../full_cusp/modules/FullCuspPaperMain.lean) · [Full verification](../../README.md#verification) · [Source order](modules.txt)

The [general theorem](../base/StrongCauchy.lean) needs a common time interval on which the smooth solution can be restarted. A separate existence time for each smooth approximation would allow those times to shrink to zero as its higher derivatives grow.

This part of the proof supplies the required uniform interval on $`\mathbb{R}\times\mathbb{T}^2`$. Both transverse periods may be chosen freely.

## The argument

1. [FriedrichsOriginalEnergy.lean](modules/FriedrichsOriginalEnergy.lean) gives the uniform construction on the cylinder. The time interval depends on the bound through six spatial derivatives. The proof propagates higher regularity on that interval.
2. [FriedrichsNativeRegularStep.lean](modules/FriedrichsNativeRegularStep.lean) returns to the original variables. In `native_regular_step`, the time radius, compact state range and energy bound are chosen **before** the starting time and the smooth initial field.
3. [FriedrichsNativeStrongOrder.lean](modules/FriedrichsNativeStrongOrder.lean) proves `Cusp.Branch.Symmetric.native_localExistence3`. Applying the [base theorem](../base/StrongCauchy.lean) gives `Cusp.Branch.Symmetric.strong_order_native3`. The [terminal atlas](../terminal_atlas/README.md) uses the same local existence theorem to describe every first point.

The continuity of the energy through order six requires some care. On a compact spatial cutoff, the seventh derivative of the perturbation enters through the flux. The remaining terms use at most six derivatives of the perturbation and seven of the fixed smooth profile. Coercivity transfers the resulting continuity to the unweighted energy.

## Check this stage

From the repository root, with the [pinned dependencies](../../lake-manifest.json) installed, run

```bash
lake build StrongCauchy
bash lean/native3/check.sh .
```

[The script](check.sh) processes [the module list](modules.txt) in order and treats warnings as errors. It writes ignored `.olean` files next to the sources under `lean/native3/modules/`. The [axiom report](axioms.txt) records the dependencies of both public statements.

To continue from an up-to-date build of this stage and the base, run `bash verify-3d.sh --full-only` from the repository root. This rebuilds the first-time atlas and the full surface proof.
