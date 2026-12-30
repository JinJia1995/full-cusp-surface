**Supplementary application** · [Main paper and method](https://github.com/JinJia1995/full-cusp-surface/tree/main) · [Paper website](https://jinjia1995.github.io/full-cusp-surface/) · [Original Lean proof](https://github.com/JinJia1995/full-cusp-surface/tree/main/lean)

# Formation of four magnetosonic cusp surfaces from one Cauchy datum

[English manuscript (PDF)](paper/MHD_Four_Cusp_Formation.pdf) · [TeX source](paper/MHD_Four_Cusp_Formation.tex) · [Lean statements](audit/FormationStatement.lean) · [Verification](VERIFY.md) · [Animation (中文)](#animation-from-characteristics-to-a-shock) · [Download this supplement](https://github.com/JinJia1995/full-cusp-surface/archive/refs/heads/supplement-mhd-four-cusps.zip)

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

## Animation: from characteristics to a shock

**[从特征线到激波 · 三维快磁声波的局部几何](docs/animations/MHD_Cusp_to_Shock_zh.mp4)** · [Download MP4](https://raw.githubusercontent.com/JinJia1995/full-cusp-surface/supplement-mhd-four-cusps/docs/animations/MHD_Cusp_to_Shock_zh.mp4) · Chinese captions, no audio · 1:11 · 1080p

This local scalar model illustrates the geometry of one fast magnetosonic family. The three chapters show characteristics compressing into a cube-root cusp (0:00), a jump spreading across the wave surface (0:32), and two shock patches meeting at a point of zero jump (0:51).

[![A frame at 0:42. The red band shows the jump between the two sides of the wave, with a normal profile and the breaking-time curve on the right.](docs/animations/MHD_Cusp_to_Shock_zh.png)](https://raw.githubusercontent.com/JinJia1995/full-cusp-surface/supplement-mhd-four-cusps/docs/animations/MHD_Cusp_to_Shock_zh.mp4)

The manuscript proves cusp formation. The subsequent shock evolution shown here belongs to the scalar model, not to a numerical simulation or a post-cusp continuation theorem for the full MHD system.

## Relation to the main repository

This branch is a separate Lake project. It imports [a fixed revision of the main method](https://github.com/JinJia1995/full-cusp-surface/tree/14401d85e91b9ce4535b75480f4a692d3281dba5) through its [Lake configuration](lakefile.toml#L5). The main proof does not import this application. No files need to be copied into the main checkout.

For the original result and its citation, see the [main branch](https://github.com/JinJia1995/full-cusp-surface/tree/main#citation). For the supplementary proof, use the [build and audit instructions](VERIFY.md).
