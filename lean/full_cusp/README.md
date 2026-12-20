# Proof guide to the full cusp surface

[Theorem 1.1](modules/FullCuspPaperMain.lean) · [Paper and Lean](../../FORMALIZATION.md) · [Verification](#verification)

The [first-time theorem](../terminal_atlas/modules/TerminalNative3.lean) identifies all points where the spatial gradient becomes unbounded at the first singular time. A line at a different transverse position can still be regular at that time. The result in this directory follows the same classical solution on **every longitudinal line** up to its own contact. On each such line $`y`$ is fixed and $`x`$ varies.

The two transverse variables have period $`2\pi`$. Write $`T(y)`$ for the contact time and $`X_*(y)`$ for the longitudinal position. The maximal classical development in the class defined below contains every point with $`0\le t<T(y)`$. On the upper graph it contains precisely the points with $`x\ne X_*(y)`$. Let $`\mathcal C`$ be the surface parametrized by $`y\mapsto(T(y),X_*(y),y)`$. Then

```math
\partial\mathcal D_{\max}\cap\{t=T(y)\}=\mathcal C.
```

In this guide $`T(y)`$ denotes the contact time written $`\mathcal T(y)`$ in the paper. Only the minimizing transverse positions occur on the first singular slice. Several transverse positions can reach their minima simultaneously. This is a statement about the incoming classical solution. It does not construct a discontinuous continuation or describe the rest of the future boundary.

## Where to start

| Question | Lean entry point |
| --- | --- |
| Where are all four parts proved together? | [`Symmetric.theorem_1_1`](modules/FullCuspPaperMain.lean#L86), [`Theorem11`](modules/FullCuspPaperMain.lean#L56) and [`PaperConclusion`](modules/FullCuspPaperMain.lean#L31) |
| How are the surface and the graph constructed? | [`Symmetric.complete_cusp_with_amplitude` and `Surface`](modules/FullCuspMain.lean), [`Detailed`](modules/FullCuspDetailed.lean) and [`Formation`](modules/FullCuspOutcome.lean) |
| Which result states the domain conclusion directly? | [`Symmetric.physical_cusp_surface`](modules/FullCuspCorollary.lean) |
| Which competitors enter the maximal development? | [`Development`](modules/FullCuspBoundary.lean), [`physicalProblem`](modules/FullCuspMaximal.lean) and [`WeakMaximalBoundary`](modules/FullCuspRepresentative.lean) |
| How do I check the proof? | [Verification](#verification) |

The theorem belongs to the namespace `Cusp.Branch`. Its signature, with implicit parameters for the state space, coefficients and profile, is

```lean
theorem Symmetric.theorem_1_1 (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    Theorem11 A D B Ω f w x₀ ℓ
```

The hypothesis records [`Symmetric` and `Profile`](../base/BranchSystem.lean) are the original ones. The coefficient matrices are smooth and self-adjoint for a common positive symmetric form of class $`C^1`$. The selected speed is simple at the central state and may lie in the middle of the spectrum. The derivative of the plane speed has a unique negative nondegenerate minimum. The precise segment and constant-tail assumptions are in `Profile`.

The result fixes the amplitude interval and a common spectral neighborhood before the time window. It then chooses a sufficiently high differentiability order and allows any fixed bounded longitudinal support interval. Its constants and smallness threshold precede the perturbation. The data are [`WeakPerturbation`](../base/SobolevData.lean) with ordered weak derivatives through order $`N+1`$. In this record `J []` is the perturbation. The letter $`J`$ in the formulas below denotes the spacing, a different quantity. The proof constructs the clock family and the cover internally.

## What the records say

For a witness `s` in `Theorem11`, the physical solution is `field s.covered`, its upper time function is `T s.covered`, and its amplitude chart is `chart s.covered`, all in `Cusp.FullAtlas.Cuts`. The following conclusions hold for that one witness.

- **The first time.** [`Solution.lifespan`](modules/FullCuspLifespan.lean) recovers the original [Cartesian lifespan](../base/ClassicalLifespan.lean). [`Formation.first_slice`](modules/FullCuspFirstSlice.lean) tests the spatial gradient in ordinary backward time neighborhoods. [`Chart.all_singular`](modules/FullCuspAtlas.lean) tests it using the clock $`t-T(y)`$ on the full incoming domain.
- **The upper surface.** The time, contact label and contact position are periodic and $`C^{10}`$. [`SurfaceBound`](modules/FullCuspSurface.lean) bounds their differences from the plane values through order eight by a constant times the original perturbation norm. Projection to the transverse coordinates gives the inverse of the surface parametrization.
- **The amplitude graph.** [`Incoming`](modules/FullCuspIncoming.lean) relates position, pulled-back state and positive spacing to the physical solution on the common strip. [`ClosedJets`](modules/FullCuspGraphGlue.lean) gives continuous extensions of the mixed derivatives through order ten and estimates their differences from the plane graph. [`Joint`](modules/FullCuspJoint.lean) gives a continuous inverse and state on the closed image, the joint incoming trace, and a uniform longitudinal Hölder bound of exponent $`1/3`$.
- **Uniform asymptotics.** [`Profiles`](modules/FullCuspProfiles.lean) gives a fixed physical tube, a two-sided bound for the longitudinal derivative and the signed cube-root trace with a uniform remainder of order $`2/3`$. [`MassExpansion`](modules/FullCuspMass.lean) gives the positive linear coefficient of the minimum spacing and a quadratic time remainder.
- **The selected family.** [`Selected` and `SimpleAt`](modules/FullCuspSimple.lean) identify the normalized eigenvector and the speed in one spectral neighborhood and prove the sign of the speed derivative along the eigenvector.

### From the graph estimates to the paper's statement

The intermediate theorem `complete_cusp_with_amplitude` gives the surface with a uniform interval near each contact. To prescribe its starting time, [`paper_tube`](modules/FullCuspPaperTube.lean) fits the whole requested interval inside the estimates. [`paper_holder`](modules/FullCuspPaperHolder.lean) uses the same physical radius and extends the longitudinal estimate to the upper boundary. [`paper_branch`](modules/FullCuspPaperBranch.lean) and [`paper_label`](modules/FullCuspPaperLabel.lean) keep one characteristic family and the moving minimum on the same amplitude strip.

For the last part of the theorem, [`paper_approximation`](modules/FullCuspPaperApprox.lean) compares the lifespans in both directions. This gives one sequence of physical solutions on flat time intervals converging to the field used throughout the surface construction. The single [theorem statement](modules/FullCuspPaperMain.lean) retains both the initial exterior equality and the approximation.

### The incoming profile

For the full differential put $`m=\min_a J(t,a,y)`$, and let $`X`$ be the position of the minimizing label. At the contact let $`B_*=J_{aa}/6`$, $`r_*=U_a`$, $`v_*=\Phi_t`$ and $`K_*=\nabla_y\Phi`$, where $`U`$ is the pulled-back state and $`\Phi`$ the position. For a bounded parameter $`\zeta`$, take the unique real $`Z`$ with $`Z+B_*Z^3=\zeta`$. Put $`n_*=(-v_*,1,-K_*)`$. At $`x=X+m^{3/2}\zeta`$ the spacetime derivative of the physical field $`u`$ satisfies

```math
m Du
=\frac{r_*\otimes n_*}{1+3B_*Z^2}+O(\sqrt m).
```

[`Gradient`](modules/FullCuspGradient.lean) bounds the error on the entire unit ball of spacetime directions. [`FrameData.windows`](modules/FullCuspMain.lean) chooses a time interval and error constant for each bound on $`|\zeta|`$, uniformly in the transverse point and the perturbation. The same estimate includes the [scaled label, spacing and state](modules/FullCuspCubic.lean).

## The domain determined by the initial data

A development is periodic on the cover and relatively open for nonnegative time. Each vertical segment back to the initial slice stays in the domain. At a state $`v`$, the [admissible spatial velocities](modules/FullCuspIntrinsic.lean) form the convex hull $`\mathcal V(v)`$ of the normalized energy velocities in (1.16). The space-time propagation cone consists of all nonnegative multiples of $`(1,w)`$ with $`w\in\mathcal V(v)`$. A causal curve parametrized by time is locally absolutely continuous and its spatial velocity belongs to this set of admissible velocities almost everywhere. [Past completeness](modules/FullCuspPastCompletion.lean) allows each such segment to extend all the way to time zero.

[`compatible_intrinsic`](modules/FullCuspMaximal.lean) proves agreement on overlaps. [`WeakMaximalBoundary`](modules/FullCuspRepresentative.lean) identifies the greatest domain as the union over developments with the same almost-everywhere initial data. Competitors may use the full open state domain. The compact set and constant speed in [`FullCuspSharp`](modules/FullCuspSharp.lean) are used to build local extensions. The [transfer to the physical cone](modules/FullCuspIntrinsicBoundary.lean) removes those restrictions from the comparison class.

## How the proof is organized

| Step | Main files |
| --- | --- |
| Realize a transverse change of time by five transported components while preserving compact support | [Shear](modules/FullCuspShear.lean), [Clock](modules/FullCuspClock.lean), [Window](modules/FullCuspWindow.lean) |
| Obtain the first-time solution and compare clocks in physical coordinates | [First-time solutions](modules/FullCuspSolve.lean), [Overlap](modules/FullCuspOverlap.lean), [Baseline](modules/FullCuspBaseline.lean) |
| Make a prescribed transverse position a first contact | [Sine coordinates](modules/FullCuspSine.lean), [separation](modules/FullCuspCover.lean), [coverage](modules/FullCuspComplete.lean) |
| Glue the solutions and compare physical derivatives up to the upper graph | [Glue](modules/FullCuspGlue.lean), [Solution](modules/FullCuspSolution.lean), [Graph](modules/FullCuspGraph.lean) |
| Cross the upper graph at every regular point | [Local comparison](modules/FullCuspLocalCompare.lean), [Restart](modules/FullCuspRestart.lean), [Continuation](modules/FullCuspContinuation.lean) |
| Control pasts and derive local energy comparison | [Compactness](modules/FullCuspPastUpper.lean), [lower semicontinuity](modules/FullCuspPastLower.lean), [distance](modules/FullCuspDistanceReal.lean), [smooth cutoff](modules/FullCuspCutoff.lean) |

The proof uses the periodic sine and cosine clocks needed for coverage. It compares the spacing at competing contacts in sine coordinates. At regular points it restarts on an earlier horizontal slice and proves agreement by local energy comparison. For causal comparison it smooths the distance to the past, preserving the sign needed in the energy inequality. These arguments give the stated conclusions without requiring a separate theorem for arbitrary clock functions or a high-order exterior continuation.

## Verification

Use Python 3.8 or later with the [pinned Lean toolchain](../../lean-toolchain) and [Lake manifest](../../lake-manifest.json). From the repository root, with the dependencies installed, run

```bash
lake exe cache get
bash verify.sh
bash lean/native3/check.sh .
bash lean/full_cusp/check.sh --jobs 3 .
```

If the base and native three-dimensional modules are already built from these sources, only the last command is needed. The default number of jobs is one. Use `--offline` if all required package objects are cached. The [checker](verify.py) rebuilds the terminal atlas and this directory in a fresh temporary directory. It treats Lean warnings as errors and checks the actual module imports against [the manifest](modules.txt).

The final check looks for the named endpoints in the Lean environment and follows the dependencies of every safe declaration in the new modules. It rejects project axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. The optional `--sources-only` mode checks manifests and source imports without checking proofs. The root command `bash verify-3d.sh` runs all stages. Use `bash verify-3d.sh --full-only` to reuse current base and native objects and rebuild the atlas and surface modules. The option `--atlas-only` checks just the earlier first-time stage.

### Local verification record

The [Lean sources](../README.md) listed in the [file checksums](../../SHA256SUMS) were checked locally with [Lean 4.19.0](../../lean-toolchain) and [Mathlib](../../lake-manifest.json) `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The base and native three-dimensional objects were reused. The 53 terminal atlas modules and 131 full cusp modules were rebuilt from source in dependency order. The final audit covered 3,759 safe declarations in the 131 modules. It also checked a direct application of `Symmetric.theorem_1_1` to the declared inputs.

A separate local run of `Lean.Replay` started with external dependencies alone. It processed 1,102 project modules in dependency order and rechecked 13,590 distinct declarations, including 9,084 theorem entries. It skipped unsafe and partial declarations and counted repeated names once after comparing their types. The axiom check on `Cusp.Branch.Symmetric.theorem_1_1` in this reconstructed environment returned `propext`, `Quot.sound` and `Classical.choice`. This additional kernel replay was independent of the build script.
