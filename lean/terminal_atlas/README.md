# The first singular set and the terminal profile

[Theorem 1.1](../full_cusp/modules/FullCuspPaperMain.lean) · [First-time theorem](modules/TerminalNative3.lean) · [Definition of the atlas](modules/TerminalAtlas.lean) · [Verification](VERIFICATION.md)

[`Cusp.Branch.Symmetric.strong_order_native3_terminal_atlas`](modules/TerminalNative3.lean) extends [the three-dimensional theorem](../native3/modules/FriedrichsNativeStrongOrder.lean) with one more conclusion for the **same solution and first time**.

The [path estimate](../base/TerminalCusp.lean) follows one incoming curve. The atlas answers a different question. Which points on the whole terminal slice see unbounded gradients in every backward neighborhood?

## From labels to physical points

Let $`a`$ denote the amplitude label and $`y`$ the two periodic coordinates. On one closed cell, $`P(a,y)`$ is the limiting longitudinal position, $`J(a,y)`$ is the spacing and $`q(a,y)`$ is the limiting state.

1. **Take a common limit.** [TerminalSmoothJets.lean](modules/TerminalSmoothJets.lean) and [TerminalClosedFiberLimit.lean](modules/TerminalClosedFiberLimit.lean) keep the positions, states and label derivatives together as the smooth lifespans approach the first time.
2. **Identify both inclusions.** [TerminalActualClassification.lean](modules/TerminalActualClassification.lean) identifies the singular set with the physical image of the zero set of $`J`$, including all period translates. At a zero, the amplitude identity forces gradient blowup. [The reverse inclusion](modules/TerminalReverseCartesian.lean) uses a positive lower bound for the spacing away from the zeros together with the exterior derivative estimate.
3. **Compute the trace.** At each contact, [the terminal geometry](modules/TerminalZeroGeometry.lean) gives $`J_{aa}>0`$ and $`q_a\ne0`$. The position satisfies $`P_a=J`$ along the corresponding label line. Since the nonnegative spacing has an interior minimum of zero, its first derivative vanishes. The cubic term of the position is therefore $`J_{aa}(\Delta a)^3/6`$.
4. **Return to a fixed physical position.** [TerminalExactLeftTrace.lean](modules/TerminalExactLeftTrace.lean) takes the limit as $`t`$ increases to $`T`$ before expanding in the longitudinal displacement. The coefficient of the real cube root is $`(6/J_{aa})^{1/3}q_a`$. This statement allows several simultaneous first points.

## Check this stage

For the full proof use the [root instructions](../../README.md#verification). To check only this first-time stage with current base and [three-dimensional local existence](../native3/README.md) objects, run the following from the repository root.

```bash
bash verify-3d.sh --atlas-only
```

This checks the [signature](check_statement.py) and runs [the build script](check.sh) in [dependency order](modules.txt). The [projection](modules/TerminalNative3Projection.lean) proves that the stronger statement implies the earlier one. The [audit](modules/TerminalAtlasAudit.lean) walks the proof dependencies from the final declaration and three intermediate results.

The script uses a fresh temporary directory for atlas objects and removes it on exit. The default Lake target covers the base library. To inspect the final declaration directly, open [TerminalNative3.lean](modules/TerminalNative3.lean).
