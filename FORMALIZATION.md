# Theorem 1.1 in Lean 4

**Formation of the Full Cusp Surface for a Simple, Genuinely Nonlinear Characteristic Family near Plane Symmetry**  
Jin Jia and Tao Luo

**[Read the paper (PDF)](paper/Formation_of_the_Full_Cusp_Surface_for_a_Simple_Genuinely_Nonlinear_Characteristic_Family_near_Plane_Symmetry.pdf)** · [Lean sources](lean/README.md)

This guide follows Theorem 1.1 on pages 23–25, including the definitions in Sections 1.3–1.6. All four parts are conclusions of [`Cusp.Branch.Symmetric.theorem_1_1`](lean/full_cusp/modules/FullCuspPaperMain.lean#L86). The theorem takes the symmetric system, the plane profile and a normalized amplitude functional as inputs. It constructs the solution, the maximal domain, the graph and the approximating sequence.

[Hypotheses](#hypotheses) · [Order of choices](#order-of-choices) · [Surface](#i-the-surface-and-the-classical-domain) · [Graph](#ii-the-amplitude-graph-up-to-contact) · [Profile](#iii-the-trace-and-the-incoming-profile) · [Approximation](#iv-approximation-on-regular-intervals) · [Verification](#verification)

## How to read the statement

The [main file](lean/full_cusp/modules/FullCuspPaperMain.lean) is easiest to read in three passes. First read the hypotheses of `Symmetric.theorem_1_1`. Next read [`Theorem11`](lean/full_cusp/modules/FullCuspPaperMain.lean#L56), stopping at `∀ J`. This separates the uniform constants from the datum. Finally read [`PaperConclusion`](lean/full_cusp/modules/FullCuspPaperMain.lean#L31) for the witness `s` and the scalar `t` obtained after the datum is fixed.

| Manuscript | Lean expression |
| --- | --- |
| Physical field $`U^{\mathrm{ph}}`$ on the incoming region | `field s.covered` |
| Contact time $`\mathcal T(y)`$ and first time $`T`$ | `T s.covered y` and `t`, linked by `least` |
| Amplitude graph | `Z := chart s.covered` |
| Contact label $`A_*(y)`$ and position $`X_*(y)`$ | `Z.center y` and `Z.location y` |
| $`\Phi,U,J`$ at $`(t,a,y)`$ | `Z.P 0 t y a`, `Z.Q 0 t y a`, `Z.P 1 t y a` |
| $`A(t,y),X(t,y),m(t,y),Q(t,y)`$ | `G.A`, `G.X`, `G.mass` and `G.centerState` applied to `s.covered y t`, with `G := s.geometry hτ hT tight` |

In the tables below, `surface` stands for the [`Surface`](lean/full_cusp/modules/FullCuspMain.lean) field of `PaperConclusion`. Write `details` for `surface.estimates.detailed` and `formation` for `details.formation`. These records [share the same graph](lean/full_cusp/modules/FullCuspDetailed.lean) and the [same physical solution](lean/full_cusp/modules/FullCuspOutcome.lean). In the approximation statement, the last two arguments before the state domain are `t` and `field s.covered`.

## Hypotheses

| Paper | Definition or proof | What is required |
| --- | --- | --- |
| Section 1.3, (1.8) | [`Branch.Symmetric`](lean/base/BranchSystem.lean) | A finite-dimensional real inner product space, an open state domain, smooth coefficients `A` and `D` and a common positive symmetric form `B` making the coefficients self-adjoint. Lean needs only one continuous derivative of `B`. |
| Section 1.4, (1.11) | [`Branch.Profile`](lean/base/BranchSystem.lean) and [`Compression.stationary`](lean/base/Cusp.lean) | Smooth profile `f` and speed `w`, constant tails, simple wave identity, a unique strict global minimum of the speed derivative with negative value and positive third derivative of the speed. Fermat's theorem at the minimum gives $`w''(\xi_*)=0`$. |
| Central family | [`Profile.tangent`, `Profile.simple`](lean/base/BranchSystem.lean), [`Selected`](lean/full_cusp/modules/FullCuspSimple.lean) | The tangent is nonzero and spans the eigenspace at the central state. The supplied row satisfies $`\ell f'(\xi_*)=1`$. The proof obtains a local branch and the strict sign of its speed derivative. |
| (1.12) | [`Profile.inside`](lean/base/BranchSystem.lean) | Every segment from the central state to a value of the profile stays in the open state domain. |
| (1.13) | [`WeakPerturbation`](lean/base/SobolevData.lean), [`WeakPartial`](lean/base/WeakConvolution.lean), [`per`](lean/full_cusp/modules/FullCuspData.lean) | Order zero is periodic almost everywhere with both periods $`2\pi`$ and vanishes almost everywhere outside the fixed interval. Each next weak derivative is defined by integration against compactly supported smooth tests. |
| (1.14) | [`size`](lean/full_cusp/modules/FullCuspSolve.lean), [`Aug.mass`](lean/full_cusp/modules/FullCuspShear.lean), [`supportCell`](lean/base/CylinderData.lean) | The square root of the sum of integrals of squared norms over the support interval times one period cell, for all ordered spatial words through length $`N+1`$, including the empty word. |

Here and below, `A` in the system denotes $`C_1`$, `D` denotes the transverse matrices, and `B` represents $`A_0`$. Lean's `Ω` denotes the **state domain** $`\mathcal U`$. The paper uses $`\Omega`$ for the spatial cylinder. The Lean input `J` is the family of weak derivatives with `J []` equal to $`h`$. The graph spacing $`J=\Phi_a`$ is a separate quantity.

The periodic Sobolev datum is represented on the cover by locally square-integrable ordered weak derivatives. The direction from the paper to this representation is obtained by lifting the datum and taking those derivatives. The integral in (1.14) already uses the same word convention. Passing to a multi-index norm counts the words of type $`\beta`$ with multiplicity $`|\beta|!/\beta!`$.

## Order of choices

1. Fix the system, profile, central label and normalized row. The proof chooses a [single branch, spectral neighborhood and label radius](lean/full_cusp/modules/FullCuspPaperBranch.lean) and an upper bound $`0<\sigma_0<T_*`$.
2. Choose $`0<\tau\leq\sigma_0`$. The order threshold is the maximum of 32 and the thresholds for the surface and the approximation.
3. Choose $`N\geq N_0`$, $`P_0\in\mathbb R`$ and $`D_0>0`$. The proof fixes a compact state range, a positive smallness threshold, all comparison constants, and a function of the observation bound for the scaled profile. See [`Uniform`](lean/full_cusp/modules/FullCuspSharp.lean), [`Constants`](lean/full_cusp/modules/FullCuspDetailed.lean) and [`Windows`](lean/full_cusp/modules/FullCuspMain.lean).
4. Choose the perturbation. The output contains one family `s` of compatible solutions obtained by changing the time coordinate, and one first time `t`. The internal data `g`, `b` and `s` are existentially quantified. The proof supplies [the three-dimensional Cauchy theory](lean/native3/modules/FriedrichsNativeStrongOrder.lean) internally.

The paper collects finitely many bounds into $`C_N`$ and $`c`$. Lean keeps the upper bounds separate and gives explicit positive lower bounds. Taking a sum of upper bounds and the minimum of the lower bounds preserves this order of choices.

## (i) The surface and the classical domain

| Claim | Fields and proofs | Content |
| --- | --- | --- |
| (1.17) | [`formation.regular`, `periodic`, `embedded`](lean/full_cusp/modules/FullCuspOutcome.lean), [`details.top`](lean/full_cusp/modules/FullCuspSurface.lean), [`Solution.topPeriod`](lean/full_cusp/modules/FullCuspSolution.lean) | The three contact functions are periodic and $`C^{10}`$. Their differences from the reference values satisfy the estimate through order eight, including order zero. Projection onto the transverse variables recovers the surface parameter. |
| Classical solution below the graph | [`Solution`](lean/full_cusp/modules/FullCuspSolution.lean), [`Uniform.buffer`](lean/full_cusp/modules/FullCuspSharp.lean) | The solution is classical with the right derivative at zero. Its values lie in `b.K`, contained in the interior of the fixed compact set `W` inside the state domain. |
| (1.18) | [`surface.maximal`](lean/full_cusp/modules/FullCuspMaximal.lean), [`surface.weak`](lean/full_cusp/modules/FullCuspRepresentative.lean), [`membership`](lean/full_cusp/modules/FullCuspCorollary.lean) | The greatest development agrees with the field below the graph. The intersection of its boundary with the graph is exactly the contact surface. At the graph time, membership in the domain is equivalent to $`x\ne X_*(y)`$. |
| (1.19) | [`least`, `timeWindow`, `timeApprox`](lean/full_cusp/modules/FullCuspPaperMain.lean#L36) | The minimum is attained. It lies in the stated half-open interval and differs from $`T_*`$ by at most a fixed multiple of the perturbation size. |
| Comparison and initial trace | [`ClassicalLifespan`](lean/base/ClassicalLifespan.lean), [`ClassicalSlab`](lean/base/ClassicalSlab.lean), [`Solution.trace`](lean/full_cusp/modules/FullCuspSolution.lean), [`PaperApprox.exterior`](lean/full_cusp/modules/FullCuspPaperApprox.lean) | Every comparison solution with the same almost-everywhere trace has lifespan at most $`T`$ and agrees on its entire interval. The initial exterior equality is pointwise and includes the two faces $`\lvert x-P_0\rvert=D_0`$. |
| (1.20) | [`singular`](lean/full_cusp/modules/FullCuspPaperMain.lean#L40), [`Formation.first_slice`](lean/full_cusp/modules/FullCuspFirstSlice.lean), [`PhysicalGradientSingular`](lean/terminal_atlas/modules/TerminalSmoothImage.lean), [`spatialGradSize`](lean/terminal_atlas/modules/TerminalPeriodicGradient.lean) | Both directions use the sum of the norms of the three spatial derivatives in ordinary backward neighborhoods. All minimizing transverse positions occur. |

### Which competitors enter the domain comparison?

The cone in (1.16) depends on the state at the current point. [`propagation_sphere`](lean/full_cusp/modules/FullCuspIntrinsic.lean) identifies the convex hull of the velocities obtained from nonzero columns with that obtained from unit columns. [`Development`](lean/full_cusp/modules/FullCuspBoundary.lean) requires the initial slice, relative openness, all vertical segments to time zero, periodicity, the equation and completeness of the past causal curves. The compact state range and constant speed used for [local continuation](lean/full_cusp/modules/FullCuspSharp.lean) do not restrict competitors in `surface.weak`. The [comparison proof](lean/full_cusp/modules/FullCuspMaximal.lean) uses the physical cone.

The following conventions explain the passage between the two descriptions.

- Periodic functions and domains are represented on the cover. A curve on a time interval lifts once its starting lift is fixed. Translations by periods preserve the equation and the cone. At positive contact times the ambient and relative boundaries agree locally.
- A relatively open vertical lower set containing the initial slice has fibers $`[0,\tau_E(z))`$. Taking the supremum along each fiber recovers the lower semicontinuous height, allowing infinity. Conversely these subgraphs are relatively open and contain the vertical segments.
- [`LocAC`](lean/full_cusp/modules/FullCuspBoundary.lean) uses the integral of the derivative on every compact subinterval. This is the integral characterization of local absolute continuity. The [past extension theorem](lean/full_cusp/modules/FullCuspPastCompletion.lean) reaches time zero.
- On a flat time interval, a comparison field can be extended by a constant outside that interval to give a total periodic function. All PDE and regularity tests are on the specified interval. For (1.20), arbitrarily small space-time balls give the same unboundedness test as separate spatial and temporal cutoffs. Since $`T>0`$, the time cutoff can be smaller than $`T`$.

## (ii) The amplitude graph up to contact

| Claim | Fields and proofs | Content |
| --- | --- | --- |
| (1.15) | [`surface.inverse`](lean/full_cusp/modules/FullCuspIncoming.lean), [`branch`](lean/full_cusp/modules/FullCuspPaperBranch.lean) | The physical state at the level is the pulled-back state, the amplitude equals its label, and the label derivative of position is positive before contact. The pair of state and transverse slopes lies in the chosen spectral neighborhood throughout the strip. |
| (1.21) | [`details.graph` and `ClosedJets`](lean/full_cusp/modules/FullCuspGraphGlue.lean#L40), [the plane graph](lean/full_cusp/modules/FullCuspGraphPlane.lean) | The triple consists of position, state and spacing. Every mixed derivative through order ten on the interior has a continuous representative on the closed strip with the stated comparison bound. Restriction to order eight and the paper's label interval gives (1.21). |
| Signs and contact | [`tube.convexity`, `tube.decrease`](lean/full_cusp/modules/FullCuspPaperTube.lean#L103), [`Chart.zero`, `unique`](lean/full_cusp/modules/FullCuspAtlas.lean#L190) and [`zero_derivative`](lean/full_cusp/modules/FullCuspAtlas.lean#L178) | Positive lower bounds for $`J_{aa}`$ and $`-J_t`$ hold through contact. The top time derivative is taken from the left. The only zero on the terminal line is at the contact label and $`J_a`$ vanishes there. |
| Minimum and motion | [`tube.minimum`, `tube.lip`](lean/full_cusp/modules/FullCuspPaperTube.lean#L108), [`minimizer`](lean/full_cusp/modules/FullCuspPaperMain.lean#L47), [`Incoming.endpoint`](lean/full_cusp/modules/FullCuspIncoming.lean) | The [unique minimizing label](lean/full_cusp/modules/FullCuspPaperLabel.lean) stays strictly inside the chosen radius. Its position is Lipschitz in time and has terminal value $`X_*(y)`$. |
| First-order expansion of $`m`$ | [`surface.minimum`](lean/full_cusp/modules/FullCuspMass.lean#L24), `tube.last` | The positive coefficient is minus the time derivative of the spacing at the fixed terminal label. The quadratic remainder has a single bound for all transverse positions and data. |
| (1.22) and both divergence statements | [`tube.rate`, `moving`, `fixed`](lean/full_cusp/modules/FullCuspPaperTube.lean#L118), [`CuspBounds`](lean/base/FiniteCusp.lean) | The upper and lower estimates start at the prescribed $`t_0`$ and include equality at the tube radius. The derivative norm tends to infinity along the moving minimum and at the fixed terminal position. |

For (1.15), $`K_i`$ is the transverse derivative of position at fixed time and label. `PaperBranch.contact` identifies its continuous value at contact with the slope used in the profile. The definitions $`W_i=\partial_i U`$ and $`V=(U_a-R(U,K))/J`$ make sense before contact by the graph estimates, branch inclusion and positivity of the denominator. The closed-strip estimate (1.21) concerns $`\Phi,U,J`$. It does not assert a closed-strip bound for this quotient.

### Why the entire prescribed interval is covered

The intermediate estimates use a time interval ending at each contact. A mere positive length would leave the start of the interval unspecified. In [the proof of Theorem 1.1](lean/full_cusp/modules/FullCuspPaperMain.lean#L86), the auxiliary construction uses $`32\tau`$ and the smallness threshold ensures

```math
|\mathcal T(y)-T_*|\leq \tau/2
\qquad (y\in\mathbb T^2).
```

The [base of the graph](lean/full_cusp/modules/FullCuspProduce.lean#L21) is then $`T_*-3(32\tau)/4=T_*-24\tau`$. The [uniform time interval for the tube estimate](lean/full_cusp/modules/FullCuspPaperTube.lean#L150) has length at least $`2\tau`$. Since $`\mathcal T(y)-t_0\leq 3\tau/2`$, the entire requested interval lies inside it. These restrictions enter the initial choice of $`\sigma_0`$.

The branch can require a smaller label interval than the one used in the initial graph estimates. The bound on the contact label is reduced to $`|A_*(y)|\leq r/4`$. Using $`J_{aa}\geq k>0`$, nonnegativity of the minimum, and $`-J_t\leq B`$ at the terminal label gives

```math
\frac{k}{2}|A(t,y)-A_*(y)|^2
\leq J(t,A_*(y),y)
\leq B(\mathcal T(y)-t).
```

This is the reason [`Setup.paper_label`](lean/full_cusp/modules/FullCuspPaperLabel.lean) can keep the minimizer inside the smaller interval with a time bound chosen before the differentiability order and support interval.

## (iii) The trace and the incoming profile

| Claim | Fields and proofs | Content |
| --- | --- | --- |
| Joint limit | [`surface.continuousTrace.contact`](lean/full_cusp/modules/FullCuspJoint.lean#L265) | The filter is approach from the whole domain `below (T s.covered)`. All space-time coordinates may vary. |
| Longitudinal continuity | [`holder`](lean/full_cusp/modules/FullCuspPaperHolder.lean#L23) | The physical field agrees with the continuous extension inside the tube. For two positions on one line the cube of the state difference is bounded by a uniform constant times their distance, including the top. The radius is the same as in (1.22). |
| (1.23) | [`details.profiles`](lean/full_cusp/modules/FullCuspProfiles.lean#L30), [`signedCbrt_cube`](lean/terminal_atlas/modules/TerminalCubicExact.lean) | First fix the physical offset and take the left time limit. The signed cube root of the offset is multiplied by the real cube root of $`6/J_{aa}`$ and by $`U_a`$ at contact. The remainder is uniformly bounded by a constant times $`\lvert\zeta\rvert^{2/3}`$. |
| (1.24), state | [`ScaledAt.solution`, `Z_eq` and `Z_unique`](lean/full_cusp/modules/FullCuspCubic.lean) | At $`X+m^{3/2}\eta`$ the estimate uses the unique real inverse of $`Z+B_*Z^3`$. The norm error in the scaled state is at most a fixed multiple of $`\sqrt m`$. |
| (1.24), differential | [`surface.profile` and `Gradient`](lean/full_cusp/modules/FullCuspGradient.lean#L33), [`Chart.conormal`](lean/full_cusp/modules/FullCuspRank.lean) | The bound holds on the full space-time unit ball. It gives all four columns in order $`t,x,y_1,y_2`$, including the negative signs in the time and transverse components. |
| Characteristic family and uniformity | [`surface.family`, `Selected` and `SimpleAt`](lean/full_cusp/modules/FullCuspSimple.lean), [`Windows`](lean/full_cusp/modules/FullCuspMain.lean) | The normalized vector and speed agree with the selected eigenpair at every contact. Its eigenspace is one-dimensional, $`\ell r_*=1`$ and the speed derivative along the vector at fixed slope is negative. Each bound on $`\lvert\eta\rvert`$ has its own positive time interval and error constant fixed before the perturbation. |

In [the glued chart](lean/full_cusp/modules/FullCuspGlue.lean#L494), `P 3` is the third label derivative of position, so it equals $`J_{aa}`$. The state derivative `Q 1` equals $`U_a`$. Thus `beta` and `vector` in the scaled profile are the $`B_*`$ and $`r_*`$ used in the trace. To see how the tensor appears in the Lean bound, apply the leading linear map to a direction $`d`$. Its value is

```math
\frac{d_x-(\Phi_t)_*d_t-K_{1*}d_{y_1}-K_{2*}d_{y_2}}
     {1+3B_*Z^2}\,r_* .
```

The directional estimate uses the same `s.positionDerivative y` as the family identification. A bound on the whole unit ball gives the matrix estimate, with a fixed dimensional factor if the matrix norm is changed.

## (iv) Approximation on regular intervals

[`PaperApprox.physical`](lean/full_cusp/modules/FullCuspPaperApprox.lean#L95) takes the **same field and the same first time** as parts (i)–(iii). Its content is [`PhysicalApproximation`](lean/full_cusp/modules/FullCuspPaperApprox.lean#L27). The two sequences of fields and lifespans are chosen before the time bound $`b`$ or the size of the spatial cell.

| Claim | Lean content |
| --- | --- |
| Smooth approximants | Positive lifespans tending to $`T`$, periodicity, exact exterior initial values including the endpoints, values in the physical state domain, smoothness and the PDE on each lifespan, and pointwise convergence on $`[0,T)`$. |
| (1.25) | [`CylinderCauchy`](lean/base/StrongComparison.lean) uses `N-1` because [`spatialDensity`](lean/base/EntryTransfer.lean#L803) sums through one more spatial derivative. With $`N\geq32`$ this is order $`N`$. The integral is a squared norm of differences on the whole cylinder, uniformly for $`0\leq t\leq b`$. |
| On every bounded cell | [`SobolevSlab`](lean/base/StrongCell.lean) and [`WeakCell`](lean/base/CellWeak.lean) identify weak derivatives. Convergence in $`L^2`$ is uniform in time through order $`N`$, with continuous limit. At order $`N+1`$ the limit is bounded and weakly continuous. For each fixed continuous linear functional on $`L^2`$, convergence of the pairings is uniform in time. |
| Common exterior | The last conjunct of `PhysicalApproximation` gives one longitudinal cutoff for the solution and **every** approximant whose lifespan exceeds $`b`$. |

To see why the sequence belongs to the correct field, compare the flat-time construction with the field obtained by gluing. They have equal initial traces almost everywhere. Applying [`ClassicalLifespan`](lean/base/ClassicalLifespan.lean) in both directions gives both inequalities between their lifespans and equality of the fields on the common half-open interval. [`PaperApprox.congr`](lean/full_cusp/modules/FullCuspPaperApprox.lean#L107) and [`Symmetric.paper_approximation`](lean/full_cusp/modules/FullCuspPaperApprox.lean#L150) then transport the conclusions. The auxiliary smooth extensions used to form spatial derivatives in `SobolevSlab` agree locally with the original approximants for all sufficiently large indices on each regular interval.

## Verification

Run the [root verification command](README.md#verification). The [checker](lean/full_cusp/verify.py) imports the listed modules, checks an application of the theorem with exactly the displayed inputs, verifies the required declarations and follows the axiom dependencies of every safe declaration in the full surface modules. See the [build and replay record](lean/full_cusp/README.md#verification).

The kernel checks the formal statement in the conventions described above. Identifying the periodic lift with the torus, converting between equivalent norms, and reading the English wording against the definitions are mathematical steps in this correspondence.

The first singular time is $`T=\min_y \mathcal T(y)`$. At each transverse position $`y`$ where $`\mathcal T(y)>T`$, Theorem 1.1 describes the same classical solution for $`T<t<\mathcal T(y)`$. The four physical applications and the continuation of the solution through a cusp by a discontinuous shock lie outside the formalized theorem.
