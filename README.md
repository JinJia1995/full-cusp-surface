# Formation of the Full Cusp Surface for a Simple, Genuinely Nonlinear Characteristic Family near Plane Symmetry

**Jin Jia** · School of Mathematics, Hunan University · <jiajin2023@hnu.edu.cn>  
**Tao Luo** · Department of Mathematics, City University of Hong Kong · <taoluo@cityu.edu.hk>

This paper studies cusp formation near a plane simple wave in three-dimensional symmetrizable first-order hyperbolic systems. The first cusps can form simultaneously at many transverse positions. At each fixed transverse position, Theorem 1.1 follows the same classical solution up to the cusp on the corresponding longitudinal line. This includes lines that reach contact after the first singular time. The characteristic family may have intermediate speed.

**[Paper website](https://jinjia1995.github.io/full-cusp-surface/)** · **[Paper (PDF)](paper/Formation_of_the_Full_Cusp_Surface_for_a_Simple_Genuinely_Nonlinear_Characteristic_Family_near_Plane_Symmetry.pdf)** · [Main ideas](summary%20of%20main%20ideas.markdown) · [Interactive animation](https://jinjia1995.github.io/full-cusp-surface/#cantor-figure) · [Citation](#citation) · [中文导读](https://jinjia1995.github.io/full-cusp-surface/zh.html)

[Lean 4 proof](lean/README.md) · [Theorem 1.1](lean/full_cusp/modules/FullCuspPaperMain.lean#L86) · [Paper and Lean](FORMALIZATION.md) · [Proof guide](lean/full_cusp/README.md) · [Verification](#verification)

On the [theorem page](https://jinjia1995.github.io/full-cusp-surface/#theorem), choose **Read Theorem 1.1** to jump to the statement on page 23. The [applications](https://jinjia1995.github.io/full-cusp-surface/#applications) link to the four corollaries. The paper, animation and proof can also be read or downloaded directly from this repository.

## Abstract

It is proved that a plane simple wave of a symmetrizable first-order hyperbolic system develops a *full surface of cusps* under small perturbations in three space dimensions. The simple, genuinely nonlinear characteristic family may be *intermediate*, as for slow magnetosonic waves in ideal magnetohydrodynamics and the slower polarization in a Kerr dielectric.

Let $`x`$ be the longitudinal coordinate and $`y\in\mathbb{T}^2`$ the transverse position. Suppose the plane wave has constant tails and the derivative of its initial speed $`w_0(x)`$ has a unique negative nondegenerate minimum. Write $`T_*=-1/\min w_0'`$ and let $`x_*`$ be the corresponding position at time $`T_*`$. For $`N`$ large and perturbations of small size $`\varepsilon`$ in $`H^{N+1}(\mathbb{R}\times\mathbb{T}^2)`$ supported in a fixed longitudinal interval, the surface is given by

```math
(t,x,y)=(\mathcal T(y),X_*(y),y),\qquad
  \|\mathcal T-T_*\|_{C^8}+\|X_*-x_*\|_{C^8}\leq C\varepsilon .
```

The initial data determine a greatest classical development in the class of time subgraphs with complete causal past. For each $`y`$, its boundary is first reached at time $`\mathcal T(y)`$ and only at $`x=X_*(y)`$. The first singular time is $`\min_y\mathcal T(y)`$. *Cusps may form simultaneously at many distinct points.* The surface also includes every later contact of this compression.

At each cusp the state has a joint limit from the region $`t<\mathcal T(y)`$. Its longitudinal trace has a two-sided cube-root singularity with an explicit nonzero coefficient. On the incoming curve of minimum spacing the longitudinal derivative grows like $`(\mathcal T(y)-t)^{-1}`$. A single cubic equation determines the leading state and the full space-time gradient on the scale $`(\mathcal T(y)-t)^{3/2}`$ about this curve.

**How the proof was found.** In our work on centered rarefaction waves with vacuum, the flux across characteristic surfaces and commutation with the prescribed fields $`-t\partial_{x_1}`$ and $`\partial_{x_2}`$ allowed the energy estimates to close with one fewer derivative of the characteristic frame than of the state.

Our attempts to extend this argument to shocks ran into a loss of one derivative. A slight tilt of the front can make $`\partial_{x_2}U`$ unbounded. Commuting with the unit tangent $`\widehat{X}`$ then brings $`N`$ derivatives of the frame into the equation for $`\widehat{X}^N(U)`$. The transport equation for the frame calls for $`N+1`$ derivatives of the state. For Euler flow the wave and vorticity equations supply a correction. Our attempts to find such a correction for general systems left terms from the other families.

In a series of exchanges with us, GPT-6.1, GPT-6.2 and GPT-6.3 Astra proposed and successively refined the two central ideas of the proof. A scalar amplitude $`a`$ of the state serves as a coordinate. Symmetrizing *after differentiation* gives a single energy for the highest derivatives of the state and of the levels $`x=\Phi(t,a,y)`$. At lower orders the normal flux controls both faster and slower waves.

The energy argument reaches the first zero of the spacing $`\partial_a\Phi`$. To reach the full surface, the time variable is changed so that any prescribed transverse position becomes a first point. Five scalar transport equations realize the change within the same class of autonomous systems.

**Applications.** For each system a relatively open set of compatible data is exhibited. The indicated quantity develops a cusp at every point of the surface.

| System | Wave | Quantity with a cusp |
| --- | --- | --- |
| Full compressible Euler | Acoustic | Pressure |
| Ideal magnetohydrodynamics | Slow magnetosonic | Gas pressure |
| Maxwell in a Kerr dielectric | Slower polarization | Electric displacement $`\mathbf D_2`$ |
| Compressible neo-Hookean solid | Compressional | Volume ratio $`\det F`$ |

## The full surface and the first singular time

Write $`y=(y_1,y_2)`$ for the transverse position, $`\mathcal T(y)`$ for its contact time and $`X_*(y)`$ for the longitudinal position of contact. Together they describe an embedded two-dimensional surface in space-time,

```math
\mathcal C=\{(\mathcal T(y),X_*(y),y):y\in\mathbb T^2\}.
```

In the class of time subgraphs with complete causal past, the greatest classical development contains the entire region $`0\le t<\mathcal T(y)`$. On the graph $`t=\mathcal T(y)`$ it contains every point except the contact itself. The first singular time is $`T=\min_y\mathcal T(y)`$. The complete first singular set is

```math
\Sigma_T=\{(X_*(y),y):\mathcal T(y)=T\}.
```

**[A Cantor set of first singularities](docs/animations/Cantor_Cusp_Formation.mp4)** · [Play the interactive version](https://jinjia1995.github.io/full-cusp-surface/#cantor-figure) · English MP4 · 23 seconds

In this illustration, the contact time $`\mathcal T(y)`$ attains its minimum precisely on $`C\times\{0\}`$ in the transverse torus, where $`C`$ is a scaled middle-thirds Cantor set. Red marks the first cusps. The drawing shows four steps of the Cantor construction. As time advances, black marks later cusps on the slice $`y_2=0`$, and turquoise shows all transverse positions that have reached contact.

[![First contact at t = T. The red segments show the fourth stage of the Cantor construction.](docs/animations/Cantor_First_Contact.png)](docs/animations/Cantor_Cusp_Formation.mp4)

The animation starts from a model contact time. Constructing initial data that realize this particular function is a separate inverse problem.

## The system and the data

The two transverse variables have period $`2\pi`$ and $`x\in\mathbb R`$. The physical field $`u`$ solves

```math
u_t+C_1(u)u_x+\sum_{i=1}^2 D_i(u)u_{y_i}=0,
\qquad u(0,x,y)=f(x)+h(x,y).
```

The smooth coefficient matrices are self-adjoint for a common positive definite symmetrizer. The selected speed can lie in the middle of the spectrum. The [system and profile](lean/base/BranchSystem.lean) satisfy the following assumptions.

- Write $`f=\bar U_0`$ for the smooth plane profile and $`w_0`$ for its initial speed. They obey $`C_1(f)f'=w_0 f'`$. Both are constant on each distant tail. The two tails may have different values.
- The derivative $`w_0'`$ has a unique minimum at $`\xi_*`$, with $`w_0'(\xi_*)<0`$ and $`w_0'''(\xi_*)>0`$. The plane breaking time is $`T_*=-1/w_0'(\xi_*)`$.
- At $`U_*=f(\xi_*)`$ the eigenspace of $`w_0(\xi_*)`$ is spanned by the nonzero vector $`f'(\xi_*)`$. The state domain contains every segment from $`U_*`$ to a point of the profile.
- The [perturbation](lean/base/SobolevData.lean) is periodic in $`y`$ and supported in a fixed bounded interval in $`x`$. Smallness is measured by the sum of squared spatial weak derivative norms through order $`N+1`$, including order zero, followed by a square root. Only $`h`$ enters this norm.

First fix a sufficiently short time window $`[T_*-\tau,T_*+\tau]`$. Then choose $`N\geq N_0(\tau)`$ and fix the support interval. The smallness threshold is uniform over perturbations with these choices.

## Why a cusp forms

Choose a row $`\ell`$ with $`\ell f'(\xi_*)=1`$. Near the compression use the amplitude $`a=\ell(u-U_*)`$ to label the levels. Denote their positions by $`x=\Phi(t,a,y)`$, their states by $`U(t,a,y)`$, and their spacing by $`J=\Phi_a`$. Differentiating the label identity at fixed time and transverse position gives

```math
J\,\ell(u_x)=1.
```

At contact the spacing has a quadratic zero in the label. Write $`A_*(y)`$ for that label. Integrating the spacing in $`a`$ gives a cubic displacement with leading coefficient $`B_*=J_{aa}/6>0`$ evaluated at contact. Inverting this relation gives the signed cube-root trace. If $`r_*=U_a`$ at contact and $`U_*^c`$ is the limiting state, then, for fixed $`y`$,

```math
\lim_{t\uparrow\mathcal T(y)} u(t,X_*(y)+\zeta,y)
= U_*^c(y)+B_*^{-1/3}r_*\sqrt[3]{\zeta}+O(|\zeta|^{2/3}).
```

The cube root is real on both sides. The coefficient is nonzero because $`\ell r_*=1`$.

Before contact, let $`X(t,y)`$ be the position of the level with the smallest spacing. Throughout a fixed tube around this position, from $`T_*-\tau`$ up to contact on the line, the longitudinal derivative satisfies

```math
\lVert u_x(t,x,y)\rVert
\asymp \frac{1}{\mathcal T(y)-t+|x-X(t,y)|^{2/3}}.
```

The derivative diverges both along this moving curve and at the fixed position $`X_*(y)`$. The [incoming profile](lean/full_cusp/README.md#the-incoming-profile) also determines all four columns of the space-time differential.

## Reading the theorem in Lean

Start with [`Cusp.Branch.Symmetric.theorem_1_1`](lean/full_cusp/modules/FullCuspPaperMain.lean#L86). Read [`Theorem11`](lean/full_cusp/modules/FullCuspPaperMain.lean#L56) for the order of choices and [`PaperConclusion`](lean/full_cusp/modules/FullCuspPaperMain.lean#L31) for the conclusions. The single witness `s` determines the field, graph and contact times. The number `t` is the minimum of those times.

| Theorem 1.1 | What the proof supplies |
| --- | --- |
| (i) Surface and classical domain | [Greatest development](lean/full_cusp/modules/FullCuspRepresentative.lean), [surface estimates](lean/full_cusp/modules/FullCuspSurface.lean), [lifespan](lean/base/ClassicalLifespan.lean) and [all first points](lean/full_cusp/modules/FullCuspFirstSlice.lean) |
| (ii) Amplitude graph | [Mixed derivatives up to contact](lean/full_cusp/modules/FullCuspGraphGlue.lean), [one characteristic family](lean/full_cusp/modules/FullCuspPaperBranch.lean) and [two-sided gradient bounds on the prescribed interval](lean/full_cusp/modules/FullCuspPaperTube.lean) |
| (iii) Trace and incoming profile | [Joint limit](lean/full_cusp/modules/FullCuspJoint.lean), [Hölder estimate](lean/full_cusp/modules/FullCuspPaperHolder.lean), [signed trace](lean/full_cusp/modules/FullCuspProfiles.lean) and [full differential](lean/full_cusp/modules/FullCuspGradient.lean) |
| (iv) Regular intervals | [One smooth sequence](lean/full_cusp/modules/FullCuspPaperApprox.lean) for the same field, with strong convergence through order $`N`$ and weak convergence at order $`N+1`$ on each bounded cell |

The [detailed correspondence](FORMALIZATION.md) explains the hypotheses, equations (1.17)–(1.25), the unnumbered assertions and the mathematical conventions used to read the Lean definitions. The four applications to Euler flow, ideal magnetohydrodynamics, a Kerr dielectric and nonlinear elasticity have separate proofs in the paper. The formal result concerns the general system up to the incoming cusp surface.

## Guide to the proof

The [summary of the main ideas](summary%20of%20main%20ideas.markdown) traces the loss of one derivative in characteristic coordinates, compares Euler flow with a slow magnetosonic wave, and derives the joint symmetric system for the state and the geometry.

At fixed physical position, a longitudinal derivative costs a factor $`1/J`$. To estimate the solution as the spacing vanishes, the proof differentiates the regular equations in amplitude coordinates and combines state and slope derivatives into columns with a common symmetric principal part. The highest and lower orders use different energy tests. For each prescribed transverse position, the proof then chooses a time coordinate in which that position is among the first to reach contact.

| Question | Where to read |
| --- | --- |
| How are the amplitude levels constructed? | [Local eigenpair](lean/base/BranchSolve.lean), [level inversion](lean/base/LevelInverse.lean) and [recovery of the spacing](lean/base/LevelRecover.lean) |
| How are the differentiated equations symmetrized? | [Mixed derivatives](lean/base/Compatible.lean), [columns](lean/base/Column.lean) and [highest-order correction](lean/base/Corrected.lean) |
| How are the energy estimates closed? | [Fluxes](lean/base/ColumnFlux.lean), [highest order](lean/base/TopTest.lean), [lower orders](lean/base/LowTest.lean) and [closure](lean/base/EnergyClosure.lean) |
| Where is the Cauchy theory proved? | [Three-dimensional local existence](lean/native3/README.md) |
| How does the first singular slice give the full surface? | [First-time atlas](lean/terminal_atlas/README.md), [coverage](lean/full_cusp/modules/FullCuspComplete.lean), [gluing](lean/full_cusp/modules/FullCuspGlue.lean) and [causal comparison](lean/full_cusp/modules/FullCuspMaximal.lean) |

## Further application of the method

The pressure coordinates and symmetric energy estimates developed here can be adapted to several interacting characteristic families. The supplementary manuscript [*Formation of four magnetosonic cusp surfaces from one Cauchy datum*](https://github.com/JinJia1995/full-cusp-surface/blob/a6b9e2093637ac6f0a4b2017c9c78e2f8d1f9d80/paper/MHD_Four_Cusp_Formation.pdf) uses this approach to show how the two fast and two slow magnetosonic families in three-dimensional ideal MHD form four distinct cusp surfaces in a single classical development.

The [supplement and its Lean 4 formalization](https://github.com/JinJia1995/full-cusp-surface/tree/supplement-mhd-four-cusps) are maintained on a separate branch with [independent verification instructions](https://github.com/JinJia1995/full-cusp-surface/blob/a6b9e2093637ac6f0a4b2017c9c78e2f8d1f9d80/VERIFY.md).

## Citation

Jin Jia and Tao Luo. *Formation of the Full Cusp Surface for a Simple, Genuinely Nonlinear Characteristic Family near Plane Symmetry.* Preprint, 2026.

[Copy citation](https://jinjia1995.github.io/full-cusp-surface/#citation) · [BibTeX](paper/Jia-Luo-2026.bib) · [RIS](paper/Jia-Luo-2026.ris) · [CFF](CITATION.cff) · [Manuscript versions](paper/README.md)

The [archived PDF](https://github.com/JinJia1995/full-cusp-surface/blob/8ecb68d6ded9f8b7d1577c94496cd25f44153630/paper/Formation_of_the_Full_Cusp_Surface_for_a_Simple_Genuinely_Nonlinear_Characteristic_Family_near_Plane_Symmetry.pdf) and the [Lean proof of this version](https://github.com/JinJia1995/full-cusp-surface/blob/8ecb68d6ded9f8b7d1577c94496cd25f44153630/lean/full_cusp/modules/FullCuspPaperMain.lean#L86) share a fixed revision. The PDF at the top of this page follows the current manuscript.

## Verification

Use [Lean 4.19.0](lean-toolchain) and the dependencies in [lake-manifest.json](lake-manifest.json). From the repository root, with Git, Bash, Python 3.8 or later and elan installed, run

```bash
lake exe cache get
bash verify-3d.sh
```

The [script](verify-3d.sh) builds the base library, the three-dimensional local existence proof, the terminal atlas and the full surface proof. The [final check](lean/full_cusp/verify.py) applies the theorem with only its stated inputs and audits the dependencies of every safe declaration in the full surface modules. The checker builds the last two stages in a temporary directory and removes their compiled files on exit. The default Lake target builds the base library.

If the base and native three-dimensional objects are current, `bash verify-3d.sh --full-only` rebuilds both the atlas and the full surface modules. The older `--atlas-only` option stops at the first singular slice. [Verification details](lean/full_cusp/README.md#verification) · [Website source and local preview](website/README.md) · [File checksums](SHA256SUMS)
