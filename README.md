**Supplementary application** · [Main paper and method](https://github.com/JinJia1995/full-cusp-surface/tree/main) · [Paper website](https://jinjia1995.github.io/full-cusp-surface/) · [Original Lean proof](https://github.com/JinJia1995/full-cusp-surface/tree/main/lean)

# Formation of four magnetosonic cusp surfaces from one Cauchy datum

[English manuscript (PDF)](paper/MHD_Four_Cusp_Formation.pdf) · [TeX source](paper/MHD_Four_Cusp_Formation.tex) · [Lean statements](audit/FormationStatement.lean) · [Verification](VERIFY.md) · [Animation](#animation-first-cusp-sets) · [Download this supplement](https://github.com/JinJia1995/full-cusp-surface/archive/refs/heads/supplement-mhd-four-cusps.zip)

The starting point is the method of Jin Jia and Tao Luo in [*Formation of the Full Cusp Surface for a Simple, Genuinely Nonlinear Characteristic Family near Plane Symmetry*](https://github.com/JinJia1995/full-cusp-surface/tree/main#guide-to-the-proof). The main paper follows one characteristic family to its full cusp surface, including transverse positions that reach contact after the first singular time.

This supplement asks what happens when **one initial perturbation excites several families**. In three-dimensional ideal compressible MHD, a single pressure bump with a small longitudinal velocity excites both fast and both slow magnetosonic modes. The waves interact before they separate. In the example of Theorem 1.1, the four surfaces form in the order right fast, right slow, left slow, left fast. The conclusion persists for a ball of compatible three-dimensional perturbations.

## From one family to four

The [pressure coordinate and differentiated symmetric energy](paper/MHD_Four_Cusp_Formation.tex#L896) come from the main work. The four-family argument also has to account for the early interaction and show that all four surfaces belong to **one greatest classical development** in the prescribed state neighborhood. Applying a single-family theorem to four unrelated solutions would not give this conclusion.

- [Joint energy estimates](MHDFourCusp/TiltedJointWindow.lean#L180) control the state and geometry on the same tilted time slices.
- [Continuation at positive spacing](MHDFourCusp/GeneralSideExtend.lean#L45) keeps the pressure charts on the original solution up to contact.
- A [common spacelike graph](MHDFourCusp/GeneralFormationStatement.lean#L32) meets the boundary precisely on the four surfaces. The [first incomplete time slice](MHDFourCusp/GeneralRoofSlice.lean#L22) has a separate characterization.

## Reading the Lean proof

The numbering below refers to **this supplement**. Start with [the expanded statement for the fixed bump](audit/FormationStatement.lean#L53) or import [`MHDFourCusp`](MHDFourCusp.lean) and open `MHDFourCusp.MHD.General`.

| Question | Lean entry point |
| --- | --- |
| What happens for the explicit bump? | [`formation_example`](MHDFourCusp/GeneralPhysicalExample.lean#L38) |
| Which other profiles satisfy the initial test? | [`formation_from_minima`](MHDFourCusp/GeneralPhysicalMinima.lean#L21) · [`uniform_from_minima`](MHDFourCusp/GeneralPhysicalCompact.lean#L21) |
| How are the physical asymptotics read from the pressure chart? | [`charts_example`](MHDFourCusp/GeneralFormationCharts.lean#L66) · [sharp limits](MHDFourCusp/GeneralPhysicalImpact.lean#L42) |
| Can the order of the four surfaces change? | [Prescribed orders, §7](audit/OrderStatement.lean#L70) · [Magnetic field, §8](audit/FieldStatement.lean#L92) · [One pressure bump, §9](audit/PeakStatement.lean#L69) |

## Animation: first cusp sets

**[First cusp sets for four magnetosonic families](https://jinjia1995.github.io/full-cusp-surface/mhd.html#animation)** · [Download MP4](https://raw.githubusercontent.com/JinJia1995/full-cusp-surface/supplement-mhd-four-cusps/docs/animations/MHD_Four_Onset_Sets.mp4) · English text, no audio · 0:48 · 1600 × 1000

Red marks the transverse positions where each family's formation time reaches its minimum. The animation follows each family separately, puts the four on a common timeline at 0:34, then compares their first cusp sets at 0:44. The four panels show four different times.

[![Three isolated points for the right fast wave, one for the right slow wave, a product involving a Cantor set for the left slow wave, and the whole torus for the left fast wave.](docs/animations/MHD_Four_Onset_Sets.png)](https://jinjia1995.github.io/full-cusp-surface/mhd.html#animation)

These are illustrative formation-time functions. The theorem identifies the first cusps of a family from its minima; it does not assert that arbitrary prescribed onset sets can be realized by MHD initial data.

## Relation to the main repository

This branch is a separate Lake project. It imports [a fixed revision of the main method](https://github.com/JinJia1995/full-cusp-surface/tree/14401d85e91b9ce4535b75480f4a692d3281dba5) through its [Lake configuration](lakefile.toml#L5). The main proof does not import this application. No files need to be copied into the main checkout.

For the original result and its citation, see the [main branch](https://github.com/JinJia1995/full-cusp-surface/tree/main#citation). For the supplementary proof, use the [build and audit instructions](VERIFY.md).
