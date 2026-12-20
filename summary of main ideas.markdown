# Summary of the main ideas

**Jin Jia and Tao Luo** · [Full paper](paper/Formation_of_the_Full_Cusp_Surface_for_a_Simple_Genuinely_Nonlinear_Characteristic_Family_near_Plane_Symmetry.pdf) · [Theorem 1.1 and its proof](FORMALIZATION.md) · [Interactive cusp surface](https://jinjia1995.github.io/full-cusp-surface/#cantor-figure)

When a wave steepens, one would like to differentiate along the wave front. The derivative in this direction can stay bounded even when each of the two coordinate derivatives is unbounded. There is a price. The direction itself is unknown. **How many derivatives of the front does it take to estimate $`N`$ tangential derivatives of the state?**

This question led us from [our work on centered rarefaction waves with vacuum](https://arxiv.org/abs/2610.18177) to the present problem. In the rarefaction fan we could stop one order below the state in estimating the characteristic frame. For a compression we kept coming back to a pair of equations. The first required $`N`$ derivatives of the frame. The second required $`N+1`$ derivatives of the state to estimate those $`N`$ derivatives of the frame.

In a series of exchanges with us, GPT-6.1, GPT-6.2 and GPT-6.3 Astra proposed and refined the two ideas that led to the proof. First, we follow the levels of a scalar amplitude of the state. Second, we differentiate the equations for the state and for the positions of the levels, and use equality of mixed derivatives to put them in a **single first-order symmetric system**. One of the resulting unknowns has a particularly simple expression,

```math
\partial^\alpha W_i
  -U_x^{\mathrm{ph}}\,\partial^\alpha K_i .
```

Here $`W_i`$ is a derivative of the state along a level, $`K_i`$ is the slope of that level, and $`U_x^{\mathrm{ph}}`$ is the large physical derivative evaluated on it. The index $`\alpha`$ counts derivatives in the new coordinates. In the characteristic calculation a large normal derivative multiplies a derivative of the frame in the source. Here the normal derivative multiplies a slope variation inside the unknown. Below we derive this formula and explain why it is only one part of the good unknown.

**Reading guide**

1. [What worked in the rarefaction fan](#what-worked-in-the-rarefaction-fan)
2. [Where the extra derivative enters](#where-the-extra-derivative-enters)
3. [How Euler recovers the derivative](#how-euler-recovers-the-derivative)
4. [What a general first-order system would have to satisfy](#what-a-general-first-order-system-would-have-to-satisfy)
5. [A test on the slow magnetosonic family](#a-test-on-the-slow-magnetosonic-family)
6. [First idea. Use the amplitude as a coordinate](#first-idea-use-the-amplitude-as-a-coordinate)
7. [Alinhac's geometric blowup and the amplitude coordinate](#alinhacs-geometric-blowup-and-the-amplitude-coordinate)
8. [Second idea. Symmetrize after differentiation](#second-idea-symmetrize-after-differentiation)
9. [The symmetric system and the good unknown](#the-symmetric-system-and-the-good-unknown)
10. [Why the two energy estimates are different](#why-the-two-energy-estimates-are-different)
11. [From the spacing to the full cusp surface](#from-the-spacing-to-the-full-cusp-surface)

## What worked in the rarefaction fan

### The characteristic frame

We first use two space dimensions, as in §1.2 of the paper. The state $`U`$ is a column with $`m`$ entries. Write

```math
\begin{aligned}
\mathcal P U&=\partial_t U+C_i(U)\partial_{x_i}U=0,\\
C(U,\xi)&=\xi_i C_i(U),\qquad i=1,2 .
\end{aligned}
```

Repeated spatial indices are summed. A positive definite symmetric matrix $`A_0(U)`$ makes $`A_0 C_i`$ symmetric. We use $`\langle V,W\rangle=V^T A_0 W`$. Let $`\lambda(U,\xi)`$ be a simple eigenvalue of $`C(U,\xi)`$ near the direction $`e_1`$. For a right-going plane wave the label $`u`$ increases to the left. Our phase is $`-u`$. Thus

```math
\begin{aligned}
u_t&=\lambda(U,-\nabla u),\\
\widehat T&=\frac{\nabla u}{|\nabla u|},
&\kappa&=\frac{1}{|\nabla u|},\\
T&=\kappa\widehat T,
&\widehat X&=(\widehat T^2,-\widehat T^1).
\end{aligned}
```

The superscripts on the unit vectors denote components. We identify a spatial vector with its directional derivative. Then $`T(u)=1`$ and $`\widehat X(u)=0`$. Put $`b=\lambda_\xi(U,-\widehat T)`$ and $`L=\partial_t+b\cdot\nabla`$. Homogeneity of degree one in the covector gives $`L(u)=0`$.

To count derivatives, differentiate the phase equation once. The derivative of the covector contributes $`-b\cdot\nabla\partial_{x_j}u`$. Moving it to the left gives

```math
L(\partial_{x_j}u)
 =|\nabla u|\,\lambda_U[\partial_{x_j}U],
```

where the row $`\lambda_U`$ is evaluated at $`(U,-\widehat T)`$. Taking the component parallel to $`\widehat T`$ gives the equation for the length of the gradient. The perpendicular component gives the equation for its direction. Equivalently,

```math
\begin{aligned}
L(\kappa)&=-\lambda_U[T(U)],\\
L(\widehat T)&=\lambda_U[\widehat X(U)]\,\widehat X .
\end{aligned}
```

These are (1.2). Even before estimating commutators we see the count. A direct transport estimate of $`N-1`$ derivatives of the frame uses $`N`$ derivatives of $`U`$.

### The fields used for commutation

In [Jia–Luo, *Multi-dimensional centered rarefaction waves of gas dynamics with vacuum states*](https://arxiv.org/abs/2610.18177), the characteristics determine the region of integration and its lateral flux. To commute the equations we first open the fan by setting $`\mathring u=x_1/t`$. At fixed $`\mathring u`$ the time derivative changes by $`\mathring u\,\partial_{x_1}`$. The equation becomes

```math
t\partial_t U+(C_1-\mathring u I)\partial_{\mathring u}U
  +tC_2\partial_{x_2}U=0.
```

The leading plane profile $`\mathring V_0`$ has speed $`\mathring u`$. Write $`\mathring U_k`$ for the approximate solution constructed from the initial profiles. The fields and the remainder to which we apply the energy identity are

```math
\begin{aligned}
\mathring T&=-t\partial_{x_1}=-\partial_{\mathring u},\\
\mathring X&=\partial_{x_2},\\
V_{k;a,b}&=\mathring T^a\mathring X^b(U-\mathring U_k).
\end{aligned}
```

Both fields are prescribed. No derivative of the unknown normal occurs when a derivative hits a coefficient of a commutation field. **We first commute and then integrate between the actual characteristics.** In particular, the normal that enters the boundary flux has never been commuted $`N`$ times.

For example, let $`r_j`$ be an orthonormal eigenbasis of $`C(U,-\widehat T)`$ in the state inner product, with eigenvalues in nondecreasing order. Expand the column $`V`$ in this basis. The matrix $`\lambda_m I-C(U,-\widehat T)`$ annihilates $`r_m`$, so the outgoing flux through a leaf of the fastest family is

```math
\langle V,(\lambda_m I-C(U,-\widehat T))V\rangle = \sum_{j=1}^{m-1}(\lambda_m-\lambda_j)\langle V,r_j\rangle^2.
```

This controls the other families where the gaps stay positive. The component along $`r_m`$ needs an interior estimate. On the plane fan write $`r=\partial_{\mathring u}\mathring V_0`$ for the derivative of the leading profile. Differentiate $`C_1 r=\mathring u r`$ and pair with $`r`$. The terms with $`\partial_{\mathring u}r`$ cancel by symmetry, leaving

```math
\langle r,(C_1)_U[r]r\rangle=|r|^2.
```

For a variation $`V`$ parallel to $`r`$, the divergence of the energy coefficients contributes $`|V|^2/t`$ and the linearized source contributes $`-2|V|^2/t`$. Their sum has the favorable sign. Near vacuum the gaps themselves shrink. The additional interior estimates needed there are given in the rarefaction paper.

One still has to recover geometric derivatives. On the right fan,

```math
\begin{aligned}
\widehat X&=-\frac{\widehat T^2}{t}\mathring T
              -\widehat T^1\mathring X,\\
T&=-\frac{\kappa\widehat T^1}{t}\mathring T
              +\kappa\widehat T^2\mathring X .
\end{aligned}
```

Here $`\widehat T^2=O(\varepsilon t)`$ and $`\kappa=t+O(\varepsilon t^2)`$. In an ordered product of $`N`$ geometric fields applied to a function, the innermost field already differentiates the function. At most $`N-1`$ derivatives can land on a frame coefficient. In the estimates uniform up to vacuum the corresponding orders are four for the state, three for the frame and spacing, and two for the induced metric and shift. See the characteristic charts, geometric estimates and commuted remainder equations in the [rarefaction paper](https://arxiv.org/abs/2610.18177).

## Where the extra derivative enters

### A small tilt can spoil a fixed derivative

Consider $`w_t+w w_{x_1}=0`$ with data $`F(x_1-\varepsilon g(x_2))`$. Before crossing,

```math
x_1=\xi+tF(\xi)+\varepsilon g(x_2),\qquad w=F(\xi).
```

Implicit differentiation gives

```math
\begin{aligned}
w_{x_1}&=\frac{F'(\xi)}{1+tF'(\xi)},\\
w_{x_2}&=-\varepsilon g'(x_2)w_{x_1},\\
(\partial_{x_2}+\varepsilon g'\partial_{x_1})w&=0 .
\end{aligned}
```

At a compression where $`g'\ne0`$, both fixed derivatives become unbounded. Making $`\varepsilon`$ smaller does not give a bound uniform up to the crossing. The last line suggests using a field tangent to the perturbed front. In a system the tangent field must be found along with the solution.

### Forming a derivative and deriving its equation

Forming $`\widehat X^N(U)`$ still uses at most $`N-1`$ derivatives of the frame. The extra derivative enters when we **derive the equation** for this quantity.

Let $`\theta=\widehat X\cdot\widehat X(\widehat T)`$. Both $`L`$ and $`\widehat X`$ annihilate $`u`$, and their commutator has zero time component. Hence $`[L,\widehat X]`$ is tangent to the one-dimensional time section of the leaf. Since $`\widehat X`$ has unit length,

```math
\begin{aligned}
[L,\widehat X]&=-\chi\widehat X,\\
\chi&=\widehat X\cdot\widehat X(b)\\
&=\widehat X\cdot b_U[\widehat X(U)]
 -\lambda_{\xi\xi}[\widehat X,\widehat X]\,\theta .
\end{aligned}
```

In the last equality we differentiated $`b=\lambda_\xi(U,-\widehat T)`$ and used $`\widehat X(\widehat T)=\theta\widehat X`$. Iteration gives

```math
[L,\widehat X^N]U
 =-\sum_{j=0}^{N-1}
 \widehat X^j\big(\chi\,\widehat X^{N-j}(U)\big).
```

Take $`j=N-1`$ and let every derivative land on $`\chi`$. The resulting term is $`-\widehat X^{N-1}(\chi)\widehat X(U)`$. Wherever the displayed Hessian coefficient is nonzero, it contains $`\widehat X^{N-1}(\theta)`$, hence $`N`$ derivatives of $`\widehat T`$. Applying $`\widehat X^N`$ to the frame equation now produces

```math
\lambda_U[\widehat X^{N+1}(U)]\,\widehat X .
```

A small coefficient multiplying an uncontrolled derivative does not supply an estimate of that derivative.


### The full system already loses a derivative at the linearized level

In the commutator just computed, $`\widehat X(U)`$ vanishes on a plane wave. One might hope that all dangerous products are at least quadratic in the perturbation. The state equation contains another term. Directly,

```math
\begin{aligned}
[\mathcal P,\widehat X]U
  &=E^j\partial_{x_j}U,\\
E^j&=(\partial_t\widehat X^j)I
  +C_i\partial_{x_i}\widehat X^j-\widehat X(C_j).
\end{aligned}
```

Thus a derivative of a coefficient of $`\widehat X`$ can multiply the large **normal** derivative of the plane wave. Let us check which part survives the state equation.

Linearize about a plane simple wave $`\bar U(t,x_1)`$ with $`\bar{\widehat T}=-e_1`$. In this calculation set $`U_1=\partial_{x_1}\bar U`$, $`W=\delta U`$, $`\Theta=\delta\widehat T^2=\delta\widehat X^1`$. A bar on a coefficient means evaluation on the plane wave in direction $`e_1`$. Then

```math
\begin{aligned}
\bar C_1 U_1&=\bar\lambda U_1,\qquad G=\lambda_U(\bar U,e_1),\\
\bar L&=\partial_t+\bar\lambda\partial_{x_1}
                 +\bar b^2\partial_{x_2},\\
\bar{\mathcal P}&=\partial_t+\bar C_i\partial_{x_i}.
\end{aligned}
```

The background frame is constant. Varying the state equation and the normal equation gives

```math
\begin{aligned}
\bar{\mathcal P}W&=-(C_1)_U[W]U_1,\\
\bar L(\Theta)&=G[\partial_{x_2}W+\Theta U_1].
\end{aligned}
```

The term $`\Theta U_1`$ is the variation of the direction of differentiation. In $`\widehat X^N(\bar U)`$, if we vary any field except the innermost one, an unchanged $`\partial_{x_2}`$ to its right already annihilates $`\bar U`$. Therefore, with $`q=\partial_{x_2}^{N-1}\Theta`$,

```math
\begin{aligned}
H_N&=\delta\big(\widehat X^N(U)\big)\\
   &=\partial_{x_2}^N W+qU_1,\qquad
\bar L(q)=G[H_N].
\end{aligned}
```

Differentiate the background equation in $`x_1`$. It gives $`\bar{\mathcal P}U_1=-(C_1)_U[U_1]U_1`$. The product rule now gives

```math
\begin{aligned}
\bar{\mathcal P}(qU_1)
 &=-q(C_1)_U[U_1]U_1+\bar L(q)U_1\\
 &\quad+(\bar C_2-\bar b^2 I)U_1\partial_{x_2}q .
\end{aligned}
```

In the normal direction we used $`\bar C_1 U_1=\bar\lambda U_1`$. In the transverse direction we added and subtracted $`\bar b^2 U_1\partial_{x_2}q`$. Add the equation for $`\partial_{x_2}^N W`$ and differentiate the equation for $`q`$ once more in $`x_2`$. We obtain (1.3),

```math
\begin{aligned}
&\bar{\mathcal P}H_N+(C_1)_U[H_N]U_1-G[H_N]U_1\\
&\qquad=(\bar C_2-\bar b^2 I)U_1\,\partial_{x_2}^N\Theta,\\
&\bar L(\partial_{x_2}^N\Theta)=G[\partial_{x_2}H_N].
\end{aligned}
```

Read the two rows in order. To estimate $`H_N`$ we need $`\partial_{x_2}^N\Theta`$ whenever its coefficient is nonzero. To estimate this derivative by the second equation alone we need $`\partial_{x_2}H_N`$. Our energy controls $`H_N`$.

There is a reason why looking at the steepening family alone can hide the loss. If $`r`$ is its unit eigenvector, differentiating the eigenvalue in the transverse covector gives $`\bar b^2=\langle r,\bar C_2 r\rangle`$. Since $`U_1`$ is parallel to $`r`$, the whole source on the right of the first row is orthogonal to $`r`$.

## How Euler recovers the derivative

### Which geometric quantity needs a correction?

In two-dimensional isentropic polytropic Euler flow let $`\beta=(\gamma-1)/2`$ and $`U=(c/\beta,v^1,v^2)^T`$. Here $`c`$ is the sound speed. On an outgoing plane simple wave with $`\bar v^2=0`$,

```math
\begin{aligned}
U_1&=\partial_{x_1}\bar U^1(1,1,0)^T,\\
G&=(\beta,1,0),\qquad \bar b^2=0,\\
\bar C_2 U_1&=\bar c\,\partial_{x_1}\bar U^1\,e_3 .
\end{aligned}
```

For this wave $`(C_1)_U[H_N]U_1=G[H_N]U_1`$. Thus the first row reduces to

```math
\bar{\mathcal P}H_N
 =\bar c\,\partial_{x_1}\bar U^1\,e_3\,
   \partial_{x_2}^N\Theta .
```

The coupling is present even for Euler. Since $`\delta\theta=\partial_{x_2}\Theta`$, the geometric factor is $`\partial_{x_2}^{N-1}\delta\theta`$. A correction to $`\delta\theta`$ involving **one** derivative of $`W`$ would have exactly the right order.

### The acoustic calculation

Freeze the equations at a constant rest state with sound speed $`c_0>0`$. We use this calculation to identify the principal cancellation. In this constant state calculation the steep background derivative has been removed, so the point is to study the geometric equation alone. Write $`u=-x_1+c_0t+f`$ to first order and let

```math
\begin{aligned}
L&=\partial_t+c_0\partial_{x_1},\\
\underline L&=\partial_t-c_0\partial_{x_1},\\
\dot\lambda&=\beta W^1+W^2 .
\end{aligned}
```

The phase equation gives $`L(f)=\dot\lambda`$, $`\Theta=\partial_{x_2}f`$ and $`L(\delta\theta)=\partial_{x_2}^2\dot\lambda`$. We need to write the last right-hand side as an $`L`$ derivative plus a term controlled separately. The linearized Euler equations read

```math
\begin{aligned}
W^1_t&=-c_0(\partial_{x_1}W^2+\partial_{x_2}W^3),\\
W^2_t&=-c_0\partial_{x_1}W^1,\\
W^3_t&=-c_0\partial_{x_2}W^1 .
\end{aligned}
```

Define $`\omega=\partial_{x_1}W^3-\partial_{x_2}W^2`$ and $`\square_0=\partial_t^2-c_0^2\Delta`$. The last two equations give $`\partial_t\omega=0`$ by equality of the mixed derivatives of $`W^1`$. Differentiate the first two equations in time and substitute again. This gives

```math
\begin{aligned}
\square_0 W^1&=0,\\
\square_0 W^2
  &=c_0^2(\partial_{x_1}\partial_{x_2}W^3
                    -\partial_{x_2}^2 W^2)\\
  &=c_0^2\partial_{x_2}\omega .
\end{aligned}
```

Now use $`L\underline L=\square_0+c_0^2\partial_{x_2}^2`$. Acting on $`\dot\lambda`$ and dividing by $`c_0^2`$ yields

```math
\frac{1}{c_0^2}L\underline L(\dot\lambda)
 =\partial_{x_2}^2\dot\lambda+\partial_{x_2}\omega .
```

The first term is precisely $`L(\delta\theta)`$. Subtraction gives the modified quantity in (1.4),

```math
L\left(\partial_{x_2}^2 f
 -\frac{1}{c_0^2}\underline L(\dot\lambda)\right)
 =-\partial_{x_2}\omega .
```

Indeed the correction itself is of first order,

```math
\begin{aligned}
-\frac{1}{c_0^2}\underline L(\dot\lambda)
 &=\frac{1+\beta}{c_0}\partial_{x_1}(W^1+W^2)\\
 &\quad+\frac{\beta}{c_0}\partial_{x_2}W^3 .
\end{aligned}
```

After $`N-1`$ tangential derivatives the correction uses $`N`$ derivatives of $`W`$. The source still contains $`\partial_{x_2}^N\omega`$, which would cost $`N+1`$ derivatives if we went back to the velocity. The independent equation for $`\omega`$ propagates exactly the required initial curl regularity. In the irrotational case the source is zero.

In three dimensions the same wave calculation gives the **trace** $`\Delta_y f`$, where $`y=(x_2,x_3)`$. The source is the negative transverse divergence of the two curl components $`\partial_{x_1}\delta v^i-\partial_{x_i}\delta v^1`$ for $`i=2,3`$. It does not give a separate wave identity for each entry of the tangential Hessian. In the nonlinear acoustical geometry the wave equations enter the evolution of the expansion through the Ricci term. Codazzi and elliptic estimates recover the trace-free part. Vorticity and entropy require further equations. See [Christodoulou](https://doi.org/10.4171/031) and [Luk–Speck](https://doi.org/10.2140/apde.2024.17.831), especially Appendix A of the latter.

## What a general first-order system would have to satisfy

Freeze a two-dimensional system at $`(U_*,e_1)`$. In this section set

```math
\begin{aligned}
M&=C_1-\lambda I,\qquad G=\lambda_U,\\
C_1^\circ&=C_2-\lambda_{\xi_2} I,\\
L&=\partial_t+\lambda\partial_{x_1}
                   +\lambda_{\xi_2}\partial_{x_2}.
\end{aligned}
```

The subscript on $`C_1^\circ`$ counts the first transverse direction. For the phase perturbation $`f`$ and the state perturbation $`W`$, write spatial derivatives as subscripts. Then

```math
\begin{aligned}
L(f)&=G[W],\\
L(W)&=-MW_1-C_1^\circ W_2.
\end{aligned}
```

Try $`f_{22}+pW_1+qW_2`$ with constant rows $`p,q`$. The state equation eliminates any time derivative in a first-order correction. Direct differentiation gives

```math
\begin{aligned}
&L(f_{22}+pW_1+qW_2)\\
&\quad=-pM W_{11}-(p C_1^\circ+qM)W_{12}\\
&\qquad+(G-q C_1^\circ)W_{22}.
\end{aligned}
```

For unrestricted initial jets, cancellation without an auxiliary equation requires

```math
pM=0,\quad qM=-pC_1^\circ,\quad qC_1^\circ=G .
```

The first two identities follow a familiar pattern. Let $`r`$ be the normalized eigenvector. Differentiating its eigenvalue equation gives $`Mr_{\xi_2}=-C_1^\circ r`$. Simplicity and self-adjointness give all solutions of the first two equations,

```math
\begin{aligned}
p&=\alpha\langle r,\cdot\rangle,\\
q&=\alpha\langle r_{\xi_2},\cdot\rangle
       +\delta\langle r,\cdot\rangle .
\end{aligned}
```

Test the last equation on $`r`$. Differentiating $`\lambda_{\xi_2}=\langle r,C_2r\rangle`$ once more gives $`G[r]=\alpha\lambda_{\xi_2\xi_2}/2`$ as a necessary condition. Even if this determines $`\alpha`$, we have tested just **one column**. We still need the row identity on all the other families.

For example, take the symmetric conservation law (1.7) with

```math
\begin{aligned}
C_1(U)&=\begin{pmatrix}1+U^1&0&0\\0&0&0\\0&0&-2\end{pmatrix},\\
C_2&=\begin{pmatrix}0&1&0\\1&0&1\\0&1&0\end{pmatrix}.
\end{aligned}
```

At $`U=0`$ the fastest speed is $`1`$, $`r=e_1`$, $`r_{\xi_2}=e_2`$, $`C_1^\circ=C_2`$ and $`G=e_1^T`$. Now

```math
q=(\delta,\alpha,0),\qquad
qC_1^\circ=(\alpha,\delta,\alpha).
```

The first component requires $`\alpha=1`$, the third $`\alpha=0`$. Equivalently, $`W=(1,0,-1)^T g(x_2)`$ is stationary since $`C_2`$ kills its polarization, but $`f=tg(x_2)`$ satisfies the phase equation. Applying $`L`$ to any proposed correction leaves $`g''(x_2)`$.

The Euler calculation warns us to ask one more question. Could the surviving term be a derivative of an independently transported quantity? In magnetohydrodynamics we must also respect the magnetic divergence constraint. We can test both issues on one physical perturbation.


## A test on the slow magnetosonic family

### Magnetic pressure and gas pressure

Use the rest state from Appendix A.4. The density and sound speed are one, $`\gamma p_0=1`$, and the magnetic field is $`h=(1,1,0)`$. Write $`W=(\delta p,\delta v,\delta B,\delta S)`$. For this calculation set $`q=\delta p`$, $`u=\delta v`$, $`b=\delta B`$, $`\Pi=q+h\cdot b`$ and $`D=h\cdot\nabla`$. Thus $`u`$ here denotes velocity perturbation. We will use $`f`$ for the phase perturbation. The linearized physical equations are

```math
\begin{aligned}
q_t&=-\nabla\cdot u,\\
u_t&=-\nabla\Pi+Db,\\
b_t&=Du-h\,\nabla\cdot u,\\
\nabla\cdot b&=0,\qquad \partial_t\delta S=0 .
\end{aligned}
```

Taking the divergence of the momentum equation gives $`q_{tt}=\Delta\Pi`$. Taking its scalar product with $`h`$ gives $`h\cdot u_t=-Dq`$. Now differentiate $`\Pi_t=q_t+h\cdot b_t`$ once more. Since $`|h|^2=2`$,

```math
\Pi_{tt}=3\Delta\Pi-D^2q.
```

Eliminating $`\Pi`$ gives a fourth-order equation and its magnetosonic polynomial,

```math
\begin{aligned}
&q_{tttt}-3\Delta q_{tt}+\Delta D^2q=0,\\
&P(\tau,k)=\tau^4-3|k|^2\tau^2\\
&\qquad\quad+|k|^2(h\cdot k)^2.
\end{aligned}
```

In direction $`e_1`$ the positive slow speed $`s`$ satisfies

```math
z=s^2=\frac{3-\sqrt5}{2},\qquad 0<s<1.
```

The positive Alfvén speed is $`1`$ and the fast magnetosonic speed exceeds it. The slow wave is an intermediate family. Why does the Euler wave calculation fail here? Two independent wave equations would also give a quartic determinant. For a direct check, suppose the polynomial factored into two real quadratic forms. Since it is monic and has no cubic term, the factors would have the form

```math
(\tau^2+L_1\tau+Q_1)(\tau^2-L_1\tau+Q_2),
```

where $`L_1`$ is linear and $`Q_1,Q_2`$ are quadratic in $`k`$. The coefficient of $`\tau`$ gives $`L_1(Q_2-Q_1)=0`$. If $`L_1=0`$, the discriminant in $`\tau^2`$ must be a square. If $`Q_1=Q_2`$, the constant term must be a square. The two candidates are

```math
\begin{aligned}
&|k|^2\big(9|k|^2-4(h\cdot k)^2\big),\\
&|k|^2(h\cdot k)^2.
\end{aligned}
```

The irreducible real quadratic $`|k|^2`$ occurs exactly once in each. Neither is a square. This is the argument after (1.1) at our chosen state. Even this obstruction leaves open the possibility of a correction using another equation of the system.

### A shear satisfying the divergence constraint

Take the transverse direction $`e_3`$, perpendicular to the magnetic field and to $`e_1`$. The dispersion relation for the selected root at $`e_1+\eta e_3`$ is

```math
\tau^4-3(1+\eta^2)\tau^2+1+\eta^2=0.
```

At $`\eta=0`$ the first derivative is zero. Differentiating again and using $`3z-1=z^2`$ gives

```math
\lambda_{\xi_3}=0,\qquad
\lambda_{\xi_3\xi_3}=\frac{s^3}{2z-3}\ne0 .
```

The state equation also sees this direction. With the normalization in (A.12), the slow eigenvector $`r`$ has pressure component one, zero third velocity component and magnetic component $`(0,z/(z-1),0)`$. Its total pressure component is $`1+z/(z-1)=z`$. Hence

```math
(C_3-\lambda_{\xi_3}I)r=(0,z e_3,0,0).
```

Thus at a point of a plane compression with state derivative a nonzero multiple of $`r`$, the coupling in the first row of (1.3) is nonzero for perturbations independent of $`x_2`$ and varying in $`x_3`$.

Freeze at the constant state to test the second row. Let $`L=\partial_t+\lambda_\xi\cdot\nabla`$ and write the phase label to first order as $`-x_1+st+f`$. For any smooth $`g`$ take

```math
W=(0,h\,g(x_3),0,0),\qquad f=tg(x_3).
```

The magnetic perturbation is zero, and both $`\nabla\cdot u`$ and $`Du`$ vanish. The pressure, momentum and induction equations hold, and the entropy perturbation vanishes. The speed varies by $`\delta v^1=g(x_3)`$. Since $`L`$ has no $`x_3`$ component, $`L(f)=g(x_3)`$ and $`L(\partial_{x_j}W)=0`$ for every $`j`$. Therefore for any constant rows $`p_j`$,

```math
L\left(\Delta_y f+\sum_{j=1}^3 p_j\partial_{x_j}W\right)
  =g''(x_3).
```

Replacing the trace by contraction with the transverse Hessian of $`\lambda`$ gives $`\lambda_{\xi_3\xi_3}g''`$. Take $`g(0)=g'(0)=0`$ and $`g''(0)\ne0`$ at the initial time. Lower-order terms cannot repair this identity there.

### Why the curl argument distinguishes Euler from MHD

The same velocity shear in frozen Euler flow has $`\partial_{x_1}u^3-\partial_{x_3}u^1=-g'`$. Its negative transverse derivative gives exactly $`g''`$. Can any independently transported scalar do this for MHD?

Let $`\pi`$ be a polynomial row, so $`\pi(\nabla)W`$ is a scalar linear expression in finitely many spatial derivatives with constant coefficients. Suppose for some constant vector $`a`$,

```math
(\partial_t+a\cdot\nabla)\pi(\nabla)W=0
```

for **every** constrained solution of the frozen MHD equations. We claim that this scalar vanishes on the shear. We are testing a local differential identity, so we may use arbitrary real frequencies. It is important to test the law at general frequencies before specializing to the shear.

Take a frequency $`k`$ oblique to $`h`$. Write $`n=k/|k|`$, $`b_n=h\cdot n`$, $`H=|h-b_n n|`$ and $`d=(h-b_n n)/H`$. Assume $`b_n H\ne0`$. Set the entropy variation to zero, take the velocity in the plane spanned by $`n,d`$, and the magnetic variation along $`d`$. The constraint $`k\cdot b=0`$ holds. In the four components

```math
(q,\ n\cdot u,\ d\cdot u,\ d\cdot b)
```

the symbol closes. Indeed the longitudinal momentum row contains $`q+H(d\cdot b)`$, the other momentum row contains $`-b_n(d\cdot b)`$, and the magnetic row contains $`H(n\cdot u)-b_n(d\cdot u)`$. The matrix is

```math
|k|\begin{pmatrix}
0&1&0&0\\
1&0&0&H\\
0&0&0&-b_n\\
0&H&-b_n&0
\end{pmatrix}.
```

Its characteristic polynomial is $`P(\tau,k)`$. For oblique $`k`$ the four roots are distinct. The corresponding eigenvectors span this four-dimensional space, which contains the **same column** $`w=(0,h,0,0)`$ for every such $`k`$.

On a plane wave with eigenvector $`r_k`$ and frequency $`(k,\tau)`$, the proposed transport equation implies

```math
(a\cdot k-\tau)\pi(ik)r_k=0.
```

Fix $`a`$. The polynomial $`P(a\cdot k,k)`$ is not identically zero. If $`a`$ is not parallel to $`h`$, choose $`k`$ perpendicular to $`a`$ with $`h\cdot k\ne0`$. Its value is then $`|k|^2(h\cdot k)^2>0`$. If $`a=\alpha h`$, it equals

```math
(h\cdot k)^2\left(
\alpha^4(h\cdot k)^2+(1-3\alpha^2)|k|^2\right),
```

and the two coefficients cannot both vanish. Thus for an open dense set of $`k`$, all four factors $`a\cdot k-\tau`$ are nonzero. The row $`\pi(ik)`$ annihilates the four eigenvectors and hence $`w`$.

Now $`\pi(ik)w`$ is polynomial in $`k`$. Its vanishing extends to every frequency, including the exceptional direction $`e_3`$ of the shear. Consequently $`\pi(\nabla)(w\,g(x_3))=0`$. Even derivatives of finitely many such scalars cannot provide $`g''`$.

**Scope of the test.** This excludes a local first-order correction of the indicated expansion with a residual supplied by independent homogeneous scalar transport laws of the above form. Coupled auxiliary systems, nonlocal corrections and other uses of characteristic coordinates remain possible. In particular, the existence of entropy and Alfvén modes is consistent with the calculation.

## First idea. Use the amplitude as a coordinate

### Compare positions at a fixed state value

We return to three space dimensions and the notation of §§1.3–1.5. The physical state is $`U^{\mathrm{ph}}(t,x,y)`$, where $`x=x_1`$ and $`y=(y_1,y_2)=(x_2,x_3)`$. Put $`D_i=C_{i+1}`$. From here on repeated transverse indices run from 1 to 2. The equation is

```math
U_t^{\mathrm{ph}}+C_1 U_x^{\mathrm{ph}}
     +D_i\partial_i^{\mathrm{ph}}U^{\mathrm{ph}}=0.
```

The derivative $`\partial_i^{\mathrm{ph}}`$ holds $`x`$ fixed. Let $`\bar U_0(\xi)`$ be the plane initial profile and $`w_0(\xi)`$ its speed. In a simple wave,

```math
\begin{aligned}
C_1(\bar U_0)\bar U_0'&=w_0\bar U_0',\\
X(t,\xi)&=\xi+t w_0(\xi),\\
\bar U^{\mathrm{ph}}(t,X(t,\xi),y)&=\bar U_0(\xi).
\end{aligned}
```

The derivative $`w_0'`$ has a unique negative nondegenerate minimum at $`\xi_*`$. The map $`X`$ first loses invertibility in the differential sense at $`T_*=-1/w_0'(\xi_*)`$. Put $`U_*=\bar U_0(\xi_*)`$. We assume that $`\bar U_0'(\xi_*)`$ is nonzero and spans the eigenspace of the selected simple speed there. Choose a fixed linear functional $`\ell`$ with $`\ell\bar U_0'(\xi_*)=1`$. Define

```math
a^{\mathrm{ph}}=\ell(U^{\mathrm{ph}}-U_*).
```

At the initial center $`\partial_x\bar a^{\mathrm{ph}}=1`$. Locally the amplitude distinguishes neighboring plane characteristics. We use only this increasing branch. Solve for the position and pull back the state,

```math
\begin{aligned}
&a^{\mathrm{ph}}(t,\Phi(t,a,y),y)=a,\\
&U(t,a,y)=U^{\mathrm{ph}}(t,\Phi(t,a,y),y).
\end{aligned}
```

A small longitudinal translation by $`s`$ changes the state at a fixed physical point to first order by $`-s U_x^{\mathrm{ph}}`$, which becomes large. At fixed amplitude the same translation adds exactly $`s`$ to $`\Phi`$ and leaves $`U`$ unchanged. This is why comparing positions of levels is useful even before we write their equations.

### The spacing, the slopes and the polarization

From now on $`\partial_i`$ holds $`a`$ fixed. Write

```math
J=\Phi_a,\qquad K_i=\partial_i\Phi,\qquad
W_i=\partial_i U .
```

The spacing $`J`$ and slopes $`K_i`$ describe the geometry. On the graph $`\ell(U-U_*)=a`$, so

```math
\ell U_a=1,\qquad \ell W_i=\ell U_t=0.
```

The normal covector to a level is $`(1,-K_1,-K_2)`$. Put $`B=C_1-K_iD_i`$. Denote by $`\Lambda(U,K)`$ the selected simple eigenvalue of $`B`$ and by $`R(U,K)`$ its eigenvector normalized by $`\ell R=1`$. The normalization is possible near the center by the choice of $`\ell`$. Define

```math
M=B-\Lambda I,\qquad P=I-R\ell .
```

Here $`P`$ projects onto $`\ker\ell`$ along $`R`$. In general it is not the orthogonal projection. In the next calculation we need the dependence on the slopes. Set

```math
\begin{aligned}
d_i&=\Lambda_{K_i},\qquad R_i=R_{K_i},\\
C_i^\circ&=D_i+d_i I .
\end{aligned}
```

Since $`M_{K_i}=-C_i^\circ`$, differentiating $`MR=0`$ and $`\ell R=1`$ gives

```math
MR=0,\quad MR_i=C_i^\circ R,\quad \ell R_i=0 .
```

These identities hold for every simple branch. In the old calculation we also needed a row identity for $`\lambda_U`$ on every family. Here the differentiated eigenvector equation will suffice for the cancellation.

### Separate the large derivative

As long as $`J>0`$, introduce the remaining longitudinal state variable $`V`$ by

```math
F=U_a=R+JV .
```

Thus $`\ell V=0`$. Differentiating the inverse map at fixed $`a`$ and at fixed $`x`$ gives, at the corresponding physical point,

```math
\begin{aligned}
U_x^{\mathrm{ph}}&=\frac{R}{J}+V,\\
\partial_i^{\mathrm{ph}}U^{\mathrm{ph}}
   &=W_i-K_i\left(\frac{R}{J}+V\right),\\
J\,\ell U_x^{\mathrm{ph}}&=1 .
\end{aligned}
```

The singular part of the spatial gradient has rank one, with column $`R/J`$ and row $`(1,-K_1,-K_2)`$, provided $`V,W_i,K_i`$ stay bounded. The last identity prevents cancellation of the singularity. A small bound on $`U_a-R`$ alone would give only a small number divided by $`J`$. We still need an equation for $`V`$.

### The velocity of an amplitude level

For any physical column with pullback $`H`$, the pullbacks of the derivatives in time, in $`x`$ and in $`y_i`$ are respectively

```math
H_t-\frac{\Phi_t}{J}H_a,\quad
\frac{H_a}{J},\qquad
\partial_i H-\frac{K_i}{J}H_a .
```

Thus the physical operator, multiplied by $`J`$, becomes

```math
JH_t+(B-\Phi_t I)H_a+JD_i\partial_i H .
```

For $`H=U`$ use $`MF=JMV`$ and divide by $`J`$. Applying $`\ell`$ to the resulting equation determines the level velocity,

```math
\begin{aligned}
G&=MV+D_iW_i,\quad \sigma=-\ell G,\\
\Phi_t&=\Lambda-J\sigma,\\
U_t+\sigma U_a&=-G .
\end{aligned}
```

A characteristic graph moves with speed $`\Lambda`$ at the same state and slope. An amplitude level moves with speed $`\Lambda-J\sigma`$. On the reference wave $`V=W_i=K_i=0`$ and the two agree. Under perturbation the difference is of order $`J`$ once the regular columns are bounded.

Define $`D=\partial_t+\sigma\partial_a`$ and $`\mathsf D_0=D-d_j\partial_j`$. The operator we want to recover on differentiated columns is

```math
\begin{aligned}
J\mathcal L
 &=JD+M\partial_a+JD_i\partial_i\\
 &=J\mathsf D_0+M\partial_a+JC_i^\circ\partial_i .
\end{aligned}
```

All its coefficient matrices become symmetric after multiplication by $`A_0`$. The time coefficient is $`JA_0`$. The difficulty is to recover this operator when the derivatives of the geometry are also unknown.

## Alinhac's geometric blowup and the amplitude coordinate

How much of the cusp depends on the choice of label? We can answer this by writing the same solution in two sets of coordinates. The comparison also explains why we choose the label **before** deriving the energy estimates.

### The characteristic label

In [Alinhac's blowup system](https://www.numdam.org/article/JEDP_2002____A1_0.pdf#page=15), the label $`s`$ is constant on each member of a family of characteristic hypersurfaces. In the notation of §1.1 of the paper, write

```math
\begin{aligned}
x&=\phi(t,s,y),\\
v(t,s,y)&=U^{\mathrm{ph}}(t,\phi(t,s,y),y),\\
\theta&=\nabla_y\phi,\qquad \phi_t=\Lambda(v,\theta).
\end{aligned}
```

Here the derivatives of $`\phi`$ in time and in $`y`$ hold $`s`$ fixed. Recall that $`M(v,\theta)`$ is $`C_1(v)-\theta_iD_i(v)`$ minus its selected eigenvalue times the identity. The same chain rule used above gives

```math
\begin{aligned}
E&=v_t+D_i(v)v_{y_i},\\
M(v,\theta)v_s+\phi_s E&=0 .
\end{aligned}
```

One equation needs special care. Let $`\ell_\Lambda`$ be a left eigenvector for the selected speed. Multiplication by this row gives $`\phi_s\ell_\Lambda E=0`$. If we simply set $`\phi_s=0`$, this row says nothing. Alinhac divides out the spacing on the regular side and retains $`\ell_\Lambda E=0`$ up to contact, together with the complementary rows and the equation for $`\phi_t`$.

At contact $`v_s`$ belongs to the selected eigenline. When $`v_s\ne0`$, the physical derivative $`U_x^{\mathrm{ph}}=v_s/\phi_s`$ blows up even though $`v`$ and $`\phi`$ remain regular. [Alinhac's stability theory](https://doi.org/10.1007/s002050050182) shows that, under its hypotheses, a small perturbation of the data on an earlier regular slice gives blowup nearby in the same family.

### The same cusp in the two labels

Use our **fixed** row $`\ell`$ to read the amplitude on this graph. It need not be the varying left eigenvector $`\ell_\Lambda`$. Put

```math
b(t,s,y)=\ell(v(t,s,y)-U_*).
```

Near the reference compression $`\ell`$ is nonzero on the selected eigenline. Since $`v_s\ne0`$ at the cusp, $`b_s=\ell v_s\ne0`$ there. Orient $`s`$ so that $`b_s>0`$. The inverse function theorem allows us to use $`a=b(t,s,y)`$ as the label even where $`s\mapsto x`$ has zero derivative. At corresponding points,

```math
\begin{aligned}
\phi(t,s,y)&=\Phi(t,b(t,s,y),y),\\
v(t,s,y)&=U(t,b(t,s,y),y),\\
\phi_s&=J b_s,\qquad v_s=F b_s .
\end{aligned}
```

Suppose $`\phi_s=\phi_{ss}=0`$. First $`J=0`$. Differentiating once more gives $`\phi_{ss}=J_a b_s^2+J b_{ss}`$, so $`J_a=0`$. In the next derivative only one term survives. At the point in question,

```math
J_{aa}=\frac{\phi_{sss}}{b_s^3},
\qquad F=\frac{v_s}{b_s}.
```

In particular, a positive $`\phi_{sss}`$ gives a positive $`J_{aa}`$. Even the coefficient in the cube-root trace agrees. The factor $`b_s`$ from inverting the cubic cancels the one in the state derivative,

```math
\left(\frac{6}{J_{aa}}\right)^{1/3} F
=\left(\frac{6}{\phi_{sss}}\right)^{1/3} v_s .
```

### What changes in the equations?

Fixing $`s`$ and fixing $`a`$ give different derivatives. Differentiating the same identity for $`\phi`$ at fixed $`s`$ gives

```math
\begin{aligned}
\theta_i&=K_i+J b_{y_i},\\
\Lambda(v,\theta)&=\Phi_t+J b_t .
\end{aligned}
```

Both the velocity and the slope change. The characteristic speed for the slope of the amplitude level is $`\Lambda(U,K)`$. Thus in the equation $`\Phi_t=\Lambda(U,K)-J\sigma`$ one cannot in general identify $`\sigma`$ with $`b_t`$. The two graphs are tangent at contact, but an amplitude level need not be characteristic before contact.

The calculation so far assumes a regular pair $`(\phi,v)`$ is already available. To prove regularity one must estimate the unknown graph together with the state. Alinhac imposes the characteristic equation and recovers symmetry in the **linearized blowup system**. In our proof we prescribe the amplitude from the outset. This gives $`\ell F=1`$ and $`\ell W_i=0`$ throughout the regular region. We use these identities and equality of mixed derivatives to put the differentiated equations for $`V,W_i,J,K_i`$ into one symmetric system. Its time form is positive for $`J>0`$ and degenerates as $`J`$ tends to zero. The next calculation explains how we avoid asking for an extra derivative of the state.

## Second idea. Symmetrize after differentiation

### What the change of coordinates has left to do

Differentiate $`\Phi_t=\Lambda-J\sigma`$ once. Since $`\partial_a K_i=\partial_i J`$ and $`\partial_i K_j=\partial_j K_i`$, we obtain

```math
\begin{aligned}
\mathsf D_0(J)+J\sigma_a&=\Lambda_U[F],\\
\mathsf D_0(K_i)+J\partial_i\sigma&=\Lambda_U[W_i].
\end{aligned}
```

In particular, $`\Lambda_U[F]=\Lambda_U[R]+J\Lambda_U[V]`$. At the center of the plane wave $`\Lambda_U[R]=w_0'(\xi_*)<0`$. This is the leading compression. But $`\sigma=-\ell(MV+D_i W_i)`$ already involves the first derivatives of the graph. Estimating these two equations separately by transport after $`N`$ differentiations would again ask for one more derivative. The change of coordinates alone has not settled the question.

We will also use two ways of computing a transverse derivative of $`F=U_a`$. Differentiate $`R+JV`$ at fixed $`a`$. Equality of mixed derivatives gives

```math
\begin{aligned}
\partial_a W_i
 &=J\partial_i V+R_j\partial_i K_j\\
 &\quad+V\partial_i J+R_U[W_i].
\end{aligned}
```

This is (4.6). It allows a transverse derivative of $`V`$ and a derivative of the slopes to be replaced **together** by a normal derivative of $`W_i`$.

### Derive the equation for the longitudinal state derivative

We need to see how this particular pair of terms arises. Calculate $`D(F)`$ twice. In the first calculation use $`D(U)=-G`$ and $`F=U_a`$. In the second use $`F=R+JV`$. The two expressions are

```math
\begin{aligned}
D(F)&=-\partial_a G-F\sigma_a,\\
D(F)&=-R_U[G]+R_iD(K_i)\\
    &\quad+D(J)V+JD(V).
\end{aligned}
```

In the first line expand $`G=MV+D_iW_i`$. The derivative of $`M`$ in its slope argument contributes $`C_i^\circ V\partial_i J`$ to $`-\partial_a G`$. Substitution for $`\partial_a W_i`$ contributes $`-D_i V\partial_i J`$. The sum is $`d_i V\partial_i J`$. The same term occurs in $`D(J)V`$ in the second calculation, so it cancels. The terms in $`\sigma_a`$ leave $`(F-JV)\sigma_a=R\sigma_a`$. The slope derivatives give

```math
\begin{aligned}
&D_i R_j\partial_i K_j+R_i d_j\partial_j K_i\\
&\qquad=C_i^\circ R_j\partial_i K_j .
\end{aligned}
```

Thus the equation for $`V`$ has the form (4.10),

```math
\begin{aligned}
J\mathcal L(V)&+C_i^\circ R_j\partial_i K_j\\
 &+R\sigma_a-JR_i\partial_i\sigma=G_V ,
\end{aligned}
```

where the terms with no derivative of $`J,K,V,W`$ are

```math
\begin{aligned}
G_V={}&R_U[G]-R_i\Lambda_U[W_i]\\
      &-\Lambda_U[F]V-M_U[F]V\\
      &-(D_i)_U[F]W_i-D_i R_U[W_i].
\end{aligned}
```

We never differentiated the quotient $`(U_a-R)/J`$. This accounts for the absence of a derivative of $`1/J`$ in this equation.

### The equations at a single index

Let $`\partial^\alpha`$ be a product of $`n`$ derivatives in $`t,a,y_1,y_2`$. From now on the lower-case letters refer to this index,

```math
\begin{aligned}
v&=\partial^\alpha V,& w_i&=\partial^\alpha W_i,\\
\jmath&=\partial^\alpha(J-\bar J),&
k_i&=\partial^\alpha K_i .
\end{aligned}
```

The bar denotes the plane graph. We subtract the reference spacing since the reference values of $`K_i,V,W_i`$ already vanish. In particular $`w_i`$ contains $`n+1`$ derivatives of $`U`$ and $`k_i`$ contains $`n+1`$ derivatives of $`\Phi`$. At the last order, $`n=N`$ counts derivatives of the first derivatives of the graph.

A superscript $`f`$ on **one further derivative** means that it differentiates only $`v,w_i,\jmath,k_i`$ in a linear combination. For instance,

```math
\begin{aligned}
\partial_a^f(Vk_i)&=V\partial_a k_i,\\
\partial_a(Vk_i)&=V\partial_a k_i+V_a k_i.
\end{aligned}
```

The original $`\partial^\alpha`$ has already used the full product rule. This convention just separates the derivatives of order $`n+1`$ from the coefficient derivatives when we form new columns.

For $`\nu=a,y_1,y_2`$ the part of $`\partial^\alpha\partial_\nu\sigma`$ containing one further derivative of our variables is

```math
\begin{aligned}
s_\nu={}&\ell(C_j^\circ V)\partial_\nu k_j\\
 &-\ell(M\partial_\nu v+D_j\partial_\nu w_j).
\end{aligned}
```

Write $`s_i=s_{y_i}`$. The first term comes from $`M_{K_j}=-C_j^\circ`$. A derivative on the state argument of a matrix uses $`U_a=F`$ or $`\partial_i U=W_i`$ and so does not require another derivative of the new variables.

We give all the rows of (4.14), since dropping just one of the constraints would hide a cancellation. The geometric rows are

```math
\begin{aligned}
\mathsf D_0(\jmath)+Js_a&=e_{\jmath},\\
\mathsf D_0(k_i)+Js_i&=e_{k,i}.
\end{aligned}
```

The state rows follow from the equation for $`V`$ and from differentiating $`D(U)=-G`$ in $`y_i`$,

```math
\begin{aligned}
J\mathcal L(v)&+C_i^\circ R_j\partial_i k_j\\
   &+Rs_a-JR_i s_i=e_v,\\
D(w_i)&+D_j\partial_jw_i+M\partial_i v\\
   &+F s_i-C_j^\circ V\partial_j k_i=e_{w,i}.
\end{aligned}
```

The compatibility row and the exact mixed derivative identities are

```math
\begin{aligned}
\partial_a w_i
 &=J\partial_i v+R_j\partial_i k_j\\
 &\quad+V\partial_i\jmath+e_{c,i},\\
\partial_a k_i&=\partial_i\jmath,\\
\partial_i k_j&=\partial_j k_i,\qquad
\partial_i w_j=\partial_j w_i .
\end{aligned}
```

For instance, the state derivative in $`\partial_\nu\sigma`$ is $`\sigma_U[\partial_\nu U]`$ at fixed $`K,V,W`$. Moving this part to the right changes $`G_V`$ in (4.10) to the source in (4.12),

```math
f_v=G_V-R\sigma_U[F]+JR_i\sigma_U[W_i].
```

The letters $`e`$ collect the differentiated sources, reference terms and product-rule remainders as in §4.10. For example, when a positive number $`|\gamma|`$ of derivatives hits a coefficient $`A`$ in $`A\partial_\nu V`$, one gets

```math
\binom{\alpha}{\gamma}
(\partial^\gamma A)\partial_\nu\partial^{\alpha-\gamma}V .
```

This term occurs on the left and enters the corresponding error with a minus sign. The order on $`V`$ is $`n-|\gamma|+1\leq n`$. This explains the derivative count. The size of these terms as $`J`$ tends to zero is a separate issue.

Why not test the state rows directly? In the second row the term $`M\partial_i v`$ would be paired with $`Jw_i`$. Integration by parts moves the extra derivative to $`w_i`$. The first row does not contain the matching $`M\partial_i w_i`$ that would turn the pair into a divergence.

### First combination. Remove the spacing derivative

The compatibility row contains $`V\partial_i\jmath`$. Since $`\partial_i\jmath=\partial_a k_i`$, move it to the left and put

```math
Y_i=w_i-Vk_i .
```

Then

```math
\begin{aligned}
\partial_a^f Y_i&=J\partial_i v+R_j\partial_i k_j+e_{c,i},\\
\partial_j^fY_i&=\partial_i^fY_j.
\end{aligned}
```

The second equality uses the transverse mixed derivatives of both $`U`$ and $`\Phi`$. Recall $`J\mathcal L=J\mathsf D_0+M\partial_a+JC_i^\circ\partial_i`$. The spatial terms in the first state row now combine as

```math
\begin{aligned}
&M\partial_a v+C_i^\circ(J\partial_i v+R_j\partial_i k_j)\\
&\quad=\partial_a^f(Mv+C_i^\circ Y_i)-C_i^\circ e_{c,i}.
\end{aligned}
```

The expression inside this normal derivative determines the next column,

```math
Z=Mv+C_i^\circ Y_i .
```

Since $`\ell v=\ell w_i=\ell V=0`$, expansion gives $`s_\nu=-\ell\partial_\nu^f Z`$. The equality concerns the indicated derivative. The expression $`-\ell Z`$ itself need not equal $`\partial^\alpha\sigma`$.

### Second combination. Recover the physical operator on Z

Subtract $`V`$ times the slope equation from the transverse state equation. In that subtraction $`F-JV=R`$, and $`D_j+d_j I=C_j^\circ`$. Using $`\partial_j^fY_i=\partial_i^fY_j`$ gives the following pair, with $`\widehat e_i=e_{w,i}-Ve_{k,i}`$,

```math
\begin{aligned}
J\mathsf D_0(v)&+\partial_a^fZ+Rs_a-JR_i s_i\\
  &=e_v+C_i^\circ e_{c,i},\\
\mathsf D_0^f(Y_i)&+\partial_i^fZ+Rs_i=\widehat e_i .
\end{aligned}
```

Multiply the first equation by $`M`$ and the second by $`JC_i^\circ`$, then sum over the transverse index. The transport terms give $`J\mathsf D_0^f(Z)`$. The derivatives of $`Z`$ supply $`M\partial_a^f Z+JC_i^\circ\partial_i^f Z`$. The scalar derivatives add up to

```math
MR\,s_a+J(C_i^\circ R-MR_i)s_i=0 .
```

Both terms vanish by the eigenvector equation and its slope derivative. This is the central cancellation. No relation between the state derivative of the speed and all the other families has been imposed.

To restore the coefficients let $`T_\nu=\partial_\nu Z-\partial_\nu^f Z`$ for any coordinate $`\nu`$. Explicitly,

```math
\begin{aligned}
T_\nu={}&(\partial_\nu M)v+(\partial_\nu C_j^\circ)Y_j\\
         &-C_j^\circ(\partial_\nu V)k_j .
\end{aligned}
```

We have obtained the exact equation (5.6),

```math
\begin{aligned}
J\mathcal L(Z)&=M Q+J Q_0,\\
Q&=e_v+C_i^\circ e_{c,i}+T_a,\\
Q_0&=C_i^\circ\widehat e_i+T_t+\sigma T_a+D_iT_{y_i}.
\end{aligned}
```

Every source without the small factor $`J`$ has a left factor $`M`$. Even the coefficient derivative $`T_a`$ has this property, because only $`M\partial_a`$ lacks $`J`$ in the operator. This fact will determine the lower-order multiplier.

### Third combination. Remove the last transverse derivative

Since $`P=I-R\ell`$, the equation for $`Y_i`$ still reads

```math
\mathsf D_0^f(Y_i)=-P\partial_i^fZ+\widehat e_i .
```

At $`n=N`$ we cannot afford $`\partial_i^f Z`$. Multiply the equation by $`J`$ and add $`M\partial_a^fY_i+JC_j^\circ\partial_j^fY_i`$ to both sides. The terms $`-JC_j^\circ\partial_i^fY_j`$ and $`JC_j^\circ\partial_j^fY_i`$ cancel. Compatibility cancels $`-JM\partial_i v`$ with the corresponding term in $`M\partial_a^fY_i`$. Using $`MR_j=C_j^\circ R`$ leaves

```math
\begin{aligned}
J\mathcal L^f(Y_i)
  &=J\widehat e_i+M e_{c,i}\\
  &\quad-JR s_i+C_j^\circ R\partial_i k_j .
\end{aligned}
```

How can we produce the two terms on the second line with a single correction? For a column $`b`$ held fixed, the slope equation gives

```math
\begin{aligned}
J\mathcal L^f(b k_i)
 &=Jb e_{k,i}-J^2 b s_i\\
 &\quad+Mb\,\partial_a k_i+JC_j^\circ b\,\partial_j k_i .
\end{aligned}
```

Matching $`-JR s_i`$ forces $`b=R/J`$. Then $`Mb=0`$, and the last term matches as well since $`\partial_j k_i=\partial_i k_j`$. Subtract. The answer is

```math
\begin{aligned}
B_i^*&=Y_i-\frac{R}{J}k_i\\
     &=w_i-U_x^{\mathrm{ph}} k_i,\\
J\mathcal L^f(B_i^*)&=J\widehat e_i+M e_{c,i}-R e_{k,i}.
\end{aligned}
```

In this expression $`U_x^{\mathrm{ph}}`$ is evaluated at $`(t,\Phi(t,a,y),y)`$. Put $`p=U_x^{\mathrm{ph}}=V+R/J`$ at that point. Restoring the coefficient derivative gives (5.8),

```math
\begin{aligned}
J\mathcal L(B_i^*)
 &=J\widehat e_i+M e_{c,i}-R e_{k,i}\\
 &\quad-(J\mathcal L(p))k_i .
\end{aligned}
```

Only **one** derivative hits $`p`$. The apparent double pole in $`M\partial_a(R/J)`$ has numerator $`-MR\,J_a=0`$. There is also an exact check. Differentiate the physical equation in $`x`$ and pull it back. With $`B_U`$ taken at fixed slope,

```math
\begin{aligned}
&J\mathcal L(p)=-B_U[p]F-J(D_j)_U[p]W_j,\\
&(J\mathcal L(p))k_i\\
&\quad=-\big(B_U[F]F+J(D_j)_U[F]W_j\big)\frac{k_i}{J}.
\end{aligned}
```

The remaining quotient is already contained in the corrected column, since $`\ell B_i^*=-k_i/J`$.

At order zero $`B_i^*`$ is exactly the physical transverse derivative. At positive order it is essential to **differentiate the regular equations first and then form the combination**. Applying $`\partial^\alpha`$ to $`W_i-pK_i`$ would also differentiate $`p`$ up to $`N`$ times. Even its first derivative contains a derivative of $`1/J`$. The construction above avoids all those higher derivatives of the quotient.

## The symmetric system and the good unknown

### Does the correction retain the state?

It would be useless to cancel a derivative by discarding the very component we want to estimate. We can recover all of $`v,w_i,k_i`$ from $`Z,B_i^*`$. Indeed,

```math
\begin{aligned}
k_i&=-J\ell B_i^*,\qquad Y_i=P B_i^*,\\
Mv&=Z-C_i^\circ Y_i,\qquad w_i=Y_i+Vk_i .
\end{aligned}
```

The restriction of $`M`$ to $`\ker\ell`$ is injective. A vector in its kernel must be a multiple of $`R`$, while $`\ell R=1`$. On a compact neighborhood where the branch stays simple we have $`|v|\leq C|Mv|`$ on this hyperplane. We only invert on the range. The space $`\ker\ell`$ need not be invariant under $`M`$.

Write $`|w|^2=\sum_i|w_i|^2`$ and use the same convention for other tuples. The preceding reconstruction gives one side of

```math
\begin{aligned}
&J\left(|Z|^2+\sum_i |B_i^*|^2\right)\\
&\qquad\approx J(|v|^2+|w|^2)+\frac{|k|^2}{J}.
\end{aligned}
```

The other follows from the definitions, boundedness of the regular coefficients and the upper bound on $`J`$. The constants are independent of the positive minimum of $`J`$. For example, $`J|\ell B_i^*|^2=|k_i|^2/J`$ gives the last term without a loss.

### How to recover the spacing

The state estimate has not yet controlled $`\jmath`$. Moreover, at lower orders we will want a bound on the slopes without dividing by $`J`$. Seek columns whose $`\ell`$ components are exactly $`-k_i`$ and $`-\jmath`$. For the slopes simply multiply the transverse column by $`J`$,

```math
G_i=JB_i^*=JY_i-Rk_i=Jw_i-Fk_i .
```

For the spacing begin with $`-R\jmath`$. Apply $`\mathcal L^f`$, using $`\mathcal L=\mathsf D_0+(M/J)\partial_a+C_i^\circ\partial_i`$. The result is

```math
\begin{aligned}
\mathcal L^f(-R\jmath)
 &=-R e_{\jmath}+JR s_a\\
 &\quad-C_i^\circ R\partial_i\jmath .
\end{aligned}
```

Since $`\partial_i\jmath=\partial_a k_i`$, we need a multiple of $`k_i`$ whose normal derivative supplies $`C_i^\circ R\partial_a k_i`$. The identity $`MR_i=C_i^\circ R`$ selects $`JR_i k_i`$. Indeed,

```math
\begin{aligned}
\mathcal L^f(JR_i k_i)
 &=JR_i e_{k,i}-J^2R_i s_i\\
 &\quad+MR_i\partial_i\jmath
       +JC_j^\circ R_i\partial_j k_i .
\end{aligned}
```

After cancellation, the remaining terms with an extra derivative are

```math
JR s_a-J^2R_i s_i+JC_j^\circ R_i\partial_j k_i .
```

Read the equation for $`v`$ once again. Multiplied by $`J`$, its right-hand side after isolating $`J^2\mathcal L(v)`$ contains precisely the negatives of these three terms. We have found the missing column,

```math
G_a=J^2v+JR_i k_i-R\jmath .
```

The subscript names the column. It does not denote a derivative of the earlier $`G=MV+D_iW_i`$. The geometric equations (5.13) are now

```math
\begin{aligned}
\mathcal L^f(G_a)&=J e_v-R e_{\jmath}+JR_i e_{k,i},\\
\mathcal L^f(G_i)&=J e_{w,i}-F e_{k,i}+M e_{c,i}.
\end{aligned}
```

We have $`\ell G_a=-\jmath`$ and $`\ell G_i=-k_i`$. Their unweighted squares therefore control the geometry even when the state energy degenerates.

### A square first-order system

Fix the index $`\alpha`$. In fixed coordinates put

```math
\begin{aligned}
b_0&=(\jmath,k_1,k_2,v,w_1,w_2)\\
   &\in\mathbb R^3\times(\ker\ell)^3,\\
Sb_0&=(Z,B_1^*,B_2^*,G_a,G_1,G_2).
\end{aligned}
```

The matrix $`S`$ depends on the undifferentiated graph variables. It has $`6m`$ rows and $`3m`$ columns. The six state columns have relations, including $`G_i=JB_i^*`$. We now check directly that they give a square symmetric system on the $`3m`$ differentiated variables.

For each derivative direction $`\nu`$ form a block diagonal matrix $`\mathcal A^\nu`$. Its first three blocks are the coefficient of $`\partial_\nu`$ in $`A_0J\mathcal L`$ and its last three the corresponding coefficient in $`A_0\mathcal L`$. In the order $`t,a,y_i`$ the two triples are

```math
\begin{aligned}
&JA_0,\quad A_0(J\sigma I+M),\quad JA_0D_i,\\
&A_0,\quad A_0(\sigma I+M/J),\quad A_0D_i .
\end{aligned}
```

Every matrix is symmetric. Use the frozen equations for all six columns here, so the right-hand sides omit the coefficient derivatives that enter when the actual derivatives are restored. Let $`f`$ stack those six right-hand sides after multiplication by $`A_0`$. Since $`\partial_\nu^f(Sb_0)=S\partial_\nu b_0`$, we have

```math
\begin{aligned}
\sum_\nu\mathcal A^\nu S\partial_\nu b_0&=f,\\
\sum_\nu(S^T\mathcal A^\nu S)\partial_\nu b_0&=S^Tf .
\end{aligned}
```

The second equation is the promised first-order symmetric system. Its time form is

```math
\begin{aligned}
&b_0^TS^T\mathcal A^t S b_0\\
&\quad=J(|Z|^2+|B^*|^2)\\
&\qquad+|G_a|^2+\sum_i |G_i|^2\\
&\quad\approx |\jmath|^2+|k|^2+\frac{|k|^2}{J}\\
&\qquad+J(|v|^2+|w|^2).
\end{aligned}
```

It is positive definite for $`J>0`$. It is not uniformly positive down to $`J=0`$. The derivation uses the constraints of the differentiated graph. We only need the implication from a compatible differentiated solution to this system.

Why does symmetry solve the derivative problem? For any one of the symmetric matrices $`A=S^T\mathcal A^\nu S`$, the product rule gives

```math
2b_0^TA\partial_\nu b_0
 =\partial_\nu(b_0^T A b_0)-b_0^T(\partial_\nu A)b_0 .
```

The derivative of the highest-order variable goes into a divergence. The derivative in the second term acts on coefficients. There is no separate estimate of one more state derivative to insert into a transport equation for the geometry.

One must simplify the geometric flux **before** differentiating its coefficients. Each geometric column has the form $`H=JX-Rb`$ for a regular column $`X`$ and a scalar $`b`$. Since $`MR=0`$ and $`M`$ is self-adjoint,

```math
\begin{aligned}
\frac{\langle H,MH\rangle}{J}
 &=\frac{\langle JX-Rb,JMX\rangle}{J}\\
 &=J\langle X,MX\rangle .
\end{aligned}
```

Estimating the derivative of $`M/J`$ in isolation would hide the cancellation in both slots.

### In what sense is this a good unknown?

For a variation of the position and of the pulled-back state, the chain rule gives

```math
\delta U=(\delta U^{\mathrm{ph}})\circ\Phi
                +U_x^{\mathrm{ph}}\,\delta\Phi .
```

Here composition means evaluation at $`(t,\Phi(t,a,y),y)`$. Alinhac makes this same subtraction in the [linearization of his scalar wave blowup system](https://www.numdam.org/article/JEDP_2002____A1_0.pdf#page=22). In his notation $`w`$ is the pulled-back scalar field and $`v`$ denotes its pulled-back physical derivative in the distinguished direction. His variation at fixed physical position is $`\dot z=\dot w-v\dot\phi`$.

We can test the cancellation by changing only the label. Compose both $`U`$ and $`\Phi`$ with $`a\mapsto a+\varepsilon\eta`$. Differentiation at $`\varepsilon=0`$ gives the extra terms $`U_a\eta`$ and $`J\eta`$. They cancel in the physical variation since $`U_a=JU_x^{\mathrm{ph}}`$.

For our first-order system the corresponding subtraction at the highest differential order is

```math
\begin{aligned}
B_i^*&=w_i-U_x^{\mathrm{ph}}k_i\\
&=\partial^\alpha\partial_i U
  -U_x^{\mathrm{ph}}\,\partial^\alpha\partial_i\Phi .
\end{aligned}
```

Here the coefficient $`U_x^{\mathrm{ph}}=R/J+V`$ itself diverges. This is why we formed the combination only after differentiating the regular equations. In (5.8) only one derivative hits the coefficient. The identity $`MR=0`$ removes the apparent double pole in $`M\partial_a(R/J)`$.

The rest of the construction is just as important. The column $`Z`$ absorbs the derivatives of the speed. The columns $`G_a,G_i`$ keep the spacing and slopes in the energy. Together they give a **system of good unknowns**. The generalized good unknown at one index is the full array $`Sb_0`$ of state and geometric derivatives. For Euler the correction in (1.4) makes a geometric quantity accessible to transport. Here the correction makes the state and geometry accessible to one symmetric energy. This is why the failure of the scalar transport test in MHD does not prevent the argument from applying to the slow wave.

## Why the two energy estimates are different

### Which norm can stay bounded?

We have accounted for the derivatives. We still need estimates that reach $`J=0`$. Let

```math
\mu(t)=\min_{|a|\leq r,\ y\in\mathbb T^2}J(t,a,y).
```

On the final interval, under the temporary smallness bounds of §7, we have $`0<\mu\leq J\leq1`$ and $`c\leq-\mu'\leq C`$ almost everywhere. A coefficient $`1/\mu`$ therefore has a logarithmically divergent time integral. The coefficient $`\mu^{-q}`$ for $`q<1`$ has a bounded integral.

The term $`|k|^2/J`$ in the time form is too strong at low orders. At order zero $`k_i=K_i`$. A small slope can persist all the way to contact. Even in a translated scalar wave $`\Phi=\bar\Phi+s\sin y_1`$, the slope is $`s\cos y_1`$ while $`J=\bar J`$. If $`\bar J`$ is comparable to $`\mu+a^2`$ near the minimum, then

```math
\int_{-\delta}^{\delta}\frac{da}{\mu+a^2}
  =\frac{2}{\sqrt\mu}\arctan\frac{\delta}{\sqrt\mu}.
```

The slope can be smooth while its contribution to the corrected energy grows without bound. At the last order the proof allows weighted growth. At low orders the proof needs uniform control.

### At order N

Use $`Z,B_i^*,G_a,G_i`$. This avoids demanding $`\partial_i Z_\alpha`$ at the last index. Let $`p=\alpha_t`$ count the time derivatives at this index. For $`n=|\alpha|`$ use the weight

```math
\begin{aligned}
\rho_\alpha&=\mu^{b_\alpha},\\
b_\alpha&=\left(\frac9{10}n+\frac3{10}p
                    -\frac{96}{5}\right)_+ .
\end{aligned}
```

Here $`x_+=\max(x,0)`$. Multiply each column by $`\rho_\alpha`$ before taking its square. The weight is one through order 16 because $`p\leq n`$ and $`(9/10+3/10)16=96/5`$. To see the role of the time count, let precisely one of the $`p`$ time derivatives fall on $`J`$ in $`J V_t`$. The product rule puts $`-pJ_t v`$ on the right. In the equation for $`Z`$ this contributes

```math
\begin{aligned}
-2pJ_t\langle Z,Mv\rangle
   &=-2pJ_t |Z|^2\\
   &\quad+2pJ_t\langle Z,C_i^\circ Y_i\rangle .
\end{aligned}
```

The first term has the wrong sign because $`J_t<0`$. Retain the exact coefficient of $`|Z|^2`$. With $`\eta=1/20`$ the compression comparison gives

```math
\frac{-J_t}{J}\leq(1+\eta)\frac{-\mu'}{\mu}.
```

The time derivative of the squared weight contributes $`-2b_\alpha(-\mu'/\mu)`$ times the weighted density. At $`n=N`$ the difference of the two coefficients, after removing the common factor two, satisfies

```math
\begin{aligned}
b_\alpha-(1+\eta)p
 &\geq\frac9{10}N-\frac34p-\frac{96}{5}\\
 &\geq\frac3{20}N-\frac{96}{5}.
\end{aligned}
```

This leaves room for the remaining terms when $`N`$ is sufficiently large. Replacing $`|Z|^2`$ by a comparable norm before this subtraction could introduce an uncontrolled constant multiplying $`p`$.

For the cross term $`p>0`$. Write $`W_i=\partial_i U`$ and $`K_i=\partial_i\Phi`$. Interchanging one time derivative with the transverse derivative gives, with $`\gamma=\alpha-e_t+e_{y_i}`$,

```math
w_i=\partial^\gamma U_t,\qquad
k_i=\partial^\gamma\Phi_t .
```

Here $`e_t,e_{y_i}`$ are unit multi-indices. The two time derivatives on the right are smooth functions of the graph variables by the level equations. At top order $`\rho_\alpha/\rho_\gamma=\mu^{3/10}`$. Removing two factors $`\sqrt J`$ in a state pairing costs at most $`\mu^{-1}`$. After this gain the cost is $`\mu^{-7/10}`$, which is integrable. Sections 8 and 9 isolate the terms that must keep their original index before making this exchange.

### Below order N

The weights in our sum of energies implement the principle of [Christodoulou's descent scheme](https://ems.press/content/book-chapter-files/19023#page=19). We allow growth at high orders and use the estimate at order $`n+1`$ to control the errors at order $`n`$, down to uniform bounds at low orders.

Use $`Z,Y_i,G_a,G_i`$. With $`Y_i`$ in place of $`B_i^*`$ the density is comparable to

```math
|\jmath|^2+|k|^2+J(|v|^2+|w|^2).
```

After restoring the coefficient derivatives in the transport equation for $`Y_i`$, we obtain

```math
\begin{aligned}
\mathsf D_0(Y_{i,\alpha})
 &=-P Z_{\alpha+e_{y_i}}+\widehat e_i\\
 &\quad-\mathsf D_0(V)k_i .
\end{aligned}
```

Here $`\partial_i^f Z_\alpha=Z_{\alpha+e_{y_i}}`$. We have one derivative to spare since $`n+1\leq N`$. The exponent increases by at most $`9/10`$ for this transverse derivative. In the energy pairing the factor $`J`$ supplies one $`\sqrt J`$ for each column, so the extra cost is at most $`\mu^{-9/10}`$.

What about $`M Q`$ in the equation for $`Z`$? It has no factor $`J`$. At the lower indices the weight may be constant. We need a different source of control.

### A flux that controls both signs of the relative speed

Choose $`\omega(a)=a`$ on $`|a|\leq\delta`$. Extend it so that $`0\leq\omega'\leq1`$, $`\omega'=0`$ outside $`|a|\leq2\delta`$ and $`|\omega|\leq2\delta`$. Test the equation for $`Z`$ by $`2A_0\mathcal H Z`$, where

```math
\mathcal H=I-\nu\omega M .
```

First choose $`\nu`$ large. Then choose $`\delta`$ small enough that $`\nu|\omega|\|M\|_{A_0}\leq1/2`$. The time density remains comparable to $`J|Z|^2`$. The part of the normal flux coming from $`M\partial_a Z`$ has symmetric matrix

```math
A_0\mathcal H M=A_0M-\nu\omega A_0 M^2 .
```

When the derivative falls on $`\omega`$, the energy identity gives the following term on the right,

```math
-\nu\omega' Z^T A_0 M^2Z=-\nu\omega'|MZ|^2 .
```

For an eigenvector of $`B`$ with speed $`\lambda_j`$ the square contains $`(\lambda_j-\Lambda)^2`$. Thus faster and slower waves give the same sign. This is the point that matters for the slow magnetosonic family.

The square matches the source since $`\langle\mathcal H Z,MQ\rangle=\langle\mathcal H MZ,Q\rangle`$. On the inner strip, where $`\omega'=1`$, Young's inequality gives

```math
\begin{aligned}
2|\langle\mathcal H Z,MQ\rangle|
 &\leq\frac{\nu}{2}|MZ|^2
       +\frac{2}{\nu}|\mathcal H Q|^2.
\end{aligned}
```

The square misses the direction $`R`$. The negative compression $`\Lambda_U[R]`$ in the spacing equation supplies the sign on that direction. In particular, differentiating $`R^T A_0 M R=0`$ and using $`MR=0`$ in both slots gives $`R^T(A_0M)_a R=0`$. This coefficient derivative cannot introduce a new pure square in the missing direction. The estimates of the remaining mixed terms are in §10.

There is a second reason to use this multiplier only below the last order. The matrices $`A_0\mathcal H D_i`$ need not be symmetric. Their antisymmetric difference is

```math
-\nu\omega A_0(MD_i-D_iM).
```

We keep $`J\langle\mathcal H Z,D_i\partial_i Z\rangle`$ in the volume integral and use the available extra transverse derivative. Treating it as a symmetric flux would omit the contribution of the matrix commutator.

### Closing the estimates

Let $`\mathcal E`$ denote the sum of the weighted energies, including the geometric columns and the differences of state and position from the plane graph. The integrals are on a fixed label strip times the transverse torus. A cutoff varies only in the two regular collars, where $`J`$ is bounded below and physical estimates apply. Let $`\varepsilon`$ bound the entrance and collar errors, a fixed multiple of the initial perturbation size. The combined inequality in §11 is

```math
\mathcal E'\leq C_N\mu^{-9/10}
                 (\mathcal E+\varepsilon^2).
```

Since $`-\mu'\geq c>0`$,

```math
\begin{aligned}
&\int_{t_0}^t\mu(s)^{-9/10}\,ds\\
 &\qquad\leq\frac{10}{c}
  \left(\mu(t_0)^{1/10}-\mu(t)^{1/10}\right).
\end{aligned}
```

Gronwall's inequality and the entrance estimate give $`\mathcal E\leq C\varepsilon^2`$ uniformly up to the first zero. To pass from the weighted state estimate to a pointwise estimate, first estimate a **time derivative** on a slice. Two more spatial derivatives suffice for the Sobolev bound in three variables. Removing one $`\sqrt J`$ costs at most $`\mu^{-1/2}`$, integrable when we now integrate in time at fixed $`(a,y)`$. This explains the count $`13+1+2=16`$ and why those low orders have weight one.

## From the spacing to the full cusp surface

On the plane graph $`\bar\Phi=\xi(a)+t\lambda(a)`$, where $`\xi(a)`$ is the inverse initial label and $`\lambda(a)=w_0(\xi(a))`$. Thus

```math
\bar J(t,a)=\bar J(T_*,a)+(T_*-t)(-\lambda'(a)).
```

Near the center $`-\lambda'`$ is bounded below by a positive constant, $`\bar J(T_*,a)\geq0`$ and $`\bar J(T_*,0)=0`$. A uniform $`O(\varepsilon)`$ estimate of $`J-\bar J`$ now has two consequences. Before $`T_*-C\varepsilon`$ every spacing stays positive. After $`T_*+C\varepsilon`$ even the central spacing would have to be negative if the regular graph still existed. This locates the first zero to order $`\varepsilon`$.

There is a difference between the first time and the full surface. Put

```math
\begin{aligned}
m(t,y)&=\min_{|a|\leq r}J(t,a,y),\\
\mu(t)&=\min_y m(t,y).
\end{aligned}
```

When $`\mu`$ reaches zero, $`m`$ may still be positive for most transverse positions $`y`$. A bound based on complete horizontal slices stops at the earliest contact. To reach a prescribed line the paper changes time by $`t=sg(y)`$ with $`g`$ positive and close to one. The transverse derivative at fixed $`s`$ is now

```math
\partial_i[J(sg(y),a,y)]
 =J_{y_i}+s(\partial_i g)J_t .
```

At a zero on a complete last slice this derivative vanishes by nonnegativity. At a later contact, $`J_{y_i}`$ need not vanish. Here $`J_{y_i}`$ differentiates the spacing at fixed physical time $`t`$ and amplitude $`a`$. Holding $`x=\Phi(t,a,y)`$ fixed instead would give $`J_{y_i}-(K_i/J)J_a`$ before contact, since $`K_i=\partial_i\Phi`$ and $`\Phi_a=J`$. Five transport equations realize these changes within one autonomous system. For a prescribed $`y^0`$ we normalize $`g(y^0)=1`$ and vary the two slopes of a slightly bent slice. The argument in §14 maximizes the time reached at $`y^0`$ and shows that a maximizing slice has a contact there. Agreement in physical coordinates on overlaps is needed before the resulting contact times can be assembled into a surface. Sections 12–17 prove this agreement, the covering property and the comparison with the greatest classical development.

At contact on each line we have $`J=J_a=0`$, $`J_{aa}>0`$ and $`J_t<0`$. Let $`A_*`$ denote the contact label and $`X_*`$ its position on this line. Since $`\Phi_a=J`$, integration at the contact time gives

```math
\begin{aligned}
\Phi-X_*&=\frac{(J_{aa})_*}{6}(a-A_*)^3\\
         &\quad+O(|a-A_*|^4).
\end{aligned}
```

Write $`r_*=(U_a)_*`$ and $`B_*=(J_{aa})_*/6`$. At contact $`r_*=R(U_*^{\,c},K_*)`$, with $`U_*^{\,c}`$ the limiting state. In particular $`\ell r_*=1`$. Take the time limit first at a fixed physical point and then let the signed distance $`\zeta`$ tend to zero. Inverting the cubic and expanding the state gives (1.23),

```math
\begin{aligned}
&\lim_{t\uparrow\mathcal T(y)}
 U^{\mathrm{ph}}(t,X_*(y)+\zeta,y)\\
&\quad=U_*^{\,c}(y)+B_*^{-1/3}r_*(y)\sqrt[3]{\zeta}\\
&\qquad+O(|\zeta|^{2/3}).
\end{aligned}
```

Here the cube root is real on both sides. Its coefficient is nonzero. Before contact the first two terms in the expansion of the position about the minimizing label $`A(t,y)`$ are $`m(t,y)(a-A)`$ and $`J_{aa}(t,A,y)(a-A)^3/6`$. They have the same size when $`|a-A|`$ is of order $`\sqrt m`$. This gives the longitudinal scale $`m^{3/2}`$ in the incoming profile.

### Which points are first?

The cubic calculation holds on every longitudinal line. To find the lines on which contact occurs first, one must also minimize $`\mathcal T(y)`$ over the transverse positions $`y`$. In the three-dimensional case of [Alinhac's wave equation paper, Theorems 2′ and 3](https://doi.org/10.1353/ajm.2001.0037), the assumption on the radiation field selects a unique first point. More precisely, if $`R_1`$ is the linear radiation field, $`\rho`$ the retarded radial variable and $`g(\omega)`$ the quadratic interaction coefficient in direction $`\omega`$, he assumes that $`g(\omega)\partial_\rho^2 R_1`$ has a unique, strictly positive, nondegenerate maximum. In his local coordinates the spacing has a single zero on the first singular slice, with positive definite Hessian in the label and angular variables.

For our plane wave all transverse positions reach contact together. Theorem 1.1 allows many positions to remain first after perturbation. With $`T=\min_y\mathcal T(y)`$, the first points are precisely

```math
\{(T,X_*(y),y):\mathcal T(y)=T\}.
```

The full surface also includes $`(\mathcal T(y),X_*(y),y)`$ on every line with $`\mathcal T(y)>T`$. This is why the proof needs both the change of time slices and uniqueness on their overlaps.

## Where to read further

- **The rarefaction argument.** Jin Jia and Tao Luo, [*Multi-dimensional centered rarefaction waves of gas dynamics with vacuum states*](https://arxiv.org/abs/2610.18177), arXiv:2610.18177 (2026). See the characteristic charts and energy identities, the geometric estimates, and the commuted equations for the profile remainder.
- **Geometric blowup.** Serge Alinhac, [*Explosion géométrique pour des systèmes quasi-linéaires*](https://www.jstor.org/stable/2374956) (1995) and [*Stability of geometric blowup*](https://doi.org/10.1007/s002050050182) (1999). His [2002 minicourse](https://doi.org/10.5802/jedp.599) discusses symmetry and stability on pp. 10 and 14, the blowup system and cusps in Part II.A.3, and the correction for a moving graph in Part II.B.1–2.
- **Acoustical geometry.** Demetrios Christodoulou, [*The Formation of Shocks in 3-Dimensional Fluids*](https://doi.org/10.4171/031), EMS Monographs in Mathematics (2007).
- **Vorticity and entropy.** Jonathan Luk and Jared Speck, [*The stability of simple plane-symmetric shock formation for three-dimensional compressible Euler flow with vorticity and entropy*](https://doi.org/10.2140/apde.2024.17.831), Analysis & PDE 17 (2024), 831–941.
- **The present paper.** [*Formation of the Full Cusp Surface for a Simple, Genuinely Nonlinear Characteristic Family near Plane Symmetry*](paper/Formation_of_the_Full_Cusp_Surface_for_a_Simple_Genuinely_Nonlinear_Characteristic_Family_near_Plane_Symmetry.pdf). Section 1.2 explains the derivative loss, the Euler correction and its limitations for MHD. For the algebra, start with (4.14), follow (5.2)–(5.8) and (5.13), then read the square system in §5.9. Sections 7–11 give the estimates. Appendix A.4 checks the slow magnetosonic family and the physical constraint.

