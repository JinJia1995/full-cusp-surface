import MHDFourCusp.PlaneBlock
import MHDFourCusp.Interaction
import MHDFourCusp.Genuine
import MHDFourCusp.Order
import MHDFourCusp.Commuted

/-!
# The differential equations of the four magnetosonic families

The only equations assumed below are the four physical rows of
`ip:system` and the scalar equation for a characteristic. The ambient state
keeps all eight components. The fixed four coordinates give the required
tangency of spatial derivatives, and hence their exact wave decomposition.

The weak components have value zero in the principal slot. This convention
allows us to keep the same finite index set in all four charts.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD.PlaneEquations

open Filter Topology Interaction PlaneBlock
open scoped ContDiff
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Field := Point → State
abbrev Scalar := Point → ℝ

/-- The local assumptions on the plane solution in physical coordinates. -/
structure SolutionAt (b : ℝ) (U : Field) (z : Point) : Prop where
  smooth : ContDiffAt ℝ 2 U z
  admissible : U z ∈ oblique
  plane : ∀ᶠ y in 𝓝 z, Plane b (U y)
  system : ∀ᶠ y in 𝓝 z, read (fderiv ℝ U y (1,0)) +
    action (U y) b (read (fderiv ℝ U y (0,1))) = 0

/-- The local assumptions on the chart, in time and label coordinates. -/
structure CharacteristicAt (i : Family) (U : Field) (X : Scalar) (q : Point) : Prop where
  smooth : ContDiffAt ℝ 2 X q
  flow : ∀ᶠ y in 𝓝 q, fderiv ℝ X y (1,0) = eigenvalue i (U (graph X y))

/-- The physical component wᵢ = ℓᵢ(U) Uₓ. -/
def wave (U : Field) (i : Family) : Scalar := component (magnetosonicRow i) U (0,1)

def pulled (U : Field) (X : Scalar) := U ∘ graph X

def amplitude (i : Family) (U : Field) (X : Scalar) (q : Point) :=
  spacing X q * wave U i (graph X q)

def weak (i : Family) (U : Field) (X : Scalar) (j : Family) (q : Point) :=
  others i (fun k => wave U k (graph X q)) j

def gap (i j : Family) (U : Field) (X : Scalar) (q : Point) :=
  eigenvalue j (pulled U X q) - eigenvalue i (pulled U X q)

/-- Coefficients of the interactions in the conservation law. -/
def pair (i : Family) (u : State) (j k : Family) :=
  coefficient (magnetosonicRow i) u (fun l => column l u) (fun l => eigenvalue l u) j k

def speedDerivative (i : Family) (u : State) (j : Family) :=
  fderiv ℝ (eigenvalue i) u (column j u)

@[simp] theorem speedDerivative_self (i : Family) (u : State) :
    speedDerivative i u i = genuine i u := rfl

theorem pair_apply (i : Family) (u : State) (j k : Family) :
    pair i u j k = (eigenvalue k u - eigenvalue j u) *
      (fderiv ℝ (magnetosonicRow i) u (column j u) (column k u) -
       fderiv ℝ (magnetosonicRow i) u (column k u) (column j u)) := rfl

theorem pair_smooth (i j k : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (fun z => pair i z j k) u := by
  have h := (magnetosonicRow_smooth i hu).fderiv_right (m := ∞) (by simp)
  have hj := column_smooth j hu
  have hk := column_smooth k hu
  simp only [pair_apply]
  exact ((eigenvalue_smooth k hu).sub (eigenvalue_smooth j hu)).mul
    (((h.clm_apply hj).clm_apply hk).sub ((h.clm_apply hk).clm_apply hj))

theorem speedDerivative_smooth (i j : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (fun z => speedDerivative i z j) u :=
  ((eigenvalue_smooth i hu).fderiv_right (m := ∞) (by simp)).clm_apply (column_smooth j hu)

variable {U : Field} {b : ℝ} {X : Scalar} {i j : Family} {z q : Point}

@[simp] theorem weak_self (i : Family) (U : Field) (X : Scalar) :
    weak i U X i = fun _ => 0 := by funext y; simp [weak, others]

theorem weak_eq (hji : j ≠ i) (U : Field) (X : Scalar) :
    weak i U X j = wave U j ∘ graph X := by
  funext y
  simp [weak, others, hji]

theorem SolutionAt.diff (h : SolutionAt b U z) : DifferentiableAt ℝ U z :=
  h.smooth.differentiableAt (by decide)

theorem SolutionAt.near (h : SolutionAt b U z) :
    ∀ᶠ y in 𝓝 z, SolutionAt b U y := by
  have ho : ∀ᶠ y in 𝓝 z, U y ∈ oblique := h.diff.continuousAt (oblique_open.mem_nhds h.admissible)
  filter_upwards [h.smooth.eventually (by decide), ho, eventually_eventually_nhds.mpr h.plane,
    eventually_eventually_nhds.mpr h.system] with y hs hu hp he
  exact ⟨hs, hu, hp, he⟩

theorem SolutionAt.ambient (h : SolutionAt b U z) :
    ∀ᶠ y in 𝓝 z, fderiv ℝ U y (1,0) = -longitudinal (U y) (fderiv ℝ U y (0,1)) := by
  filter_upwards [h.near] with y hy
  exact eq_neg_of_add_eq_zero_left ((reduced_iff hy.plane.self_of_nhds
    (derivative_tangent hy.diff hy.plane _) (derivative_tangent hy.diff hy.plane _)).mpr
    hy.system.self_of_nhds)

theorem SolutionAt.decomposition (h : SolutionAt b U z) :
    fderiv ℝ U z (0,1) = ∑ i, wave U i z • column i (U z) :=
  derivative_decompose h.diff h.plane h.admissible (0,1)

theorem SolutionAt.rows (h : SolutionAt b U z) (i : Family) :
    ∀ᶠ y in 𝓝 z, ∀ r, magnetosonicRow i (U y) (longitudinal (U y) r) =
      eigenvalue i (U y) * magnetosonicRow i (U y) r :=
  h.near.mono fun _ hy => magnetosonicRow_eigen i hy.admissible

theorem SolutionAt.row_diff (h : SolutionAt b U z) (i : Family) :
    DifferentiableAt ℝ (magnetosonicRow i) (U z) :=
  (magnetosonicRow_smooth i h.admissible).differentiableAt (by simp)

theorem SolutionAt.speed_diff (h : SolutionAt b U z) (i : Family) :
    DifferentiableAt ℝ (eigenvalue i) (U z) :=
  (eigenvalue_smooth i h.admissible).differentiableAt (by simp)

/-- Equation `ip:cons` for the physical MHD rows. -/
theorem SolutionAt.conservation (h : SolutionAt b U z) (i : Family) :
    fderiv ℝ (wave U i) z (1,0) +
      fderiv ℝ (fun y => eigenvalue i (U y) * wave U i y) z (0,1) =
    ∑ j, ∑ k with j < k, pair i (U z) j k * wave U j z * wave U k z :=
  conservation_pairs h.smooth (h.row_diff i) h.ambient (h.rows i)
    (fun j => column j (U z)) (fun j => eigenvalue j (U z)) (fun j => wave U j z)
    h.decomposition (fun j => column_eigen j h.admissible)

theorem CharacteristicAt.diff (h : CharacteristicAt i U X q) :
    DifferentiableAt ℝ X q := h.smooth.differentiableAt (by decide)

theorem CharacteristicAt.near (h : CharacteristicAt i U X q) :
    ∀ᶠ y in 𝓝 q, CharacteristicAt i U X y := by
  filter_upwards [h.smooth.eventually (by decide), eventually_eventually_nhds.mpr h.flow]
    with y hy hf
  exact ⟨hy, hf⟩

/-- The two state equations of `ip:graph`. No principal component appears
in the derivative at fixed initial label. -/
theorem CharacteristicAt.state (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) :
    let u := pulled U X q
    let W := fun j => weak i U X j q
    fderiv ℝ (pulled U X) q (1,0) =
      ∑ j, ((eigenvalue i u - eigenvalue j u) * W j) • column j u ∧
    fderiv ℝ (pulled U X) q (0,1) = amplitude i U X q • column i u +
      spacing X q • ∑ j, W j • column j u :=
  state_equations h.diff hu.diff (longitudinal (U (graph X q))) i
    (fun j => column j (U (graph X q))) (fun j => eigenvalue j (U (graph X q)))
    (fun j => wave U j (graph X q)) h.flow.self_of_nhds hu.ambient.self_of_nhds
    hu.decomposition (fun j => column_eigen j hu.admissible)

/-- The self-interaction coefficient is precisely the physical gᵢ. -/
theorem CharacteristicAt.spacing_eq (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) :
    let u := pulled U X q
    fderiv ℝ (spacing X) q (1,0) = genuine i u * amplitude i U X q +
      spacing X q * ∑ j, speedDerivative i u j * weak i U X j q :=
  spacing_equation h.smooth h.flow hu.diff (hu.speed_diff i) i
    (fun j => column j (U (graph X q))) (fun j => wave U j (graph X q)) hu.decomposition

theorem CharacteristicAt.amplitude_eq (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) :
    let u := pulled U X q
    let W := fun j => weak i U X j q
    fderiv ℝ (amplitude i U X) q (1,0) =
      amplitude i U X q * (∑ k, pair i u i k * W k) +
      spacing X q * ∑ j, ∑ k with j < k, pair i u j k * W j * W k :=
  amplitude_equation h.smooth h.flow hu.smooth (hu.row_diff i) (hu.speed_diff i)
    hu.ambient (hu.rows i) i (fun j => column j (U (graph X q)))
    (fun j => eigenvalue j (U (graph X q))) (fun j => wave U j (graph X q))
    hu.decomposition (fun j => column_eigen j hu.admissible) rfl

/-- The last row of `ip:graph`. The advective correction brings a factor
Wⱼ, so the term containing the principal wave is still linear in W. -/
theorem CharacteristicAt.weak_eqn (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) (hji : j ≠ i) :
    let u := pulled U X q
    let W := fun k => weak i U X k q
    spacing X q * fderiv ℝ (weak i U X j) q (1,0) +
      gap i j U X q * fderiv ℝ (weak i U X j) q (0,1) =
    amplitude i U X q * ((∑ k, pair j u i k * W k) - speedDerivative j u i * W j) +
      spacing X q * ((∑ k, ∑ l with k < l, pair j u k l * W k * W l) -
        (∑ k, speedDerivative j u k * W k) * W j) := by
  dsimp only
  conv_lhs => rw [weak_eq hji]
  exact other_equation h.diff hu.smooth (hu.row_diff j) (hu.speed_diff j)
    hu.ambient (hu.rows j) i j hji (fun k => column k (U (graph X q)))
    (fun k => eigenvalue k (U (graph X q))) (fun k => wave U k (graph X q))
    h.flow.self_of_nhds rfl hu.decomposition (fun k => column_eigen k hu.admissible) rfl

/-- Write the two forms of the last row as arrays acting on W. -/
def linear (i j k : Family) (u : State) :=
  pair j u i k - if k = j then speedDerivative j u i else 0

def quadratic (j k l : Family) (u : State) :=
  (if k < l then pair j u k l else 0) - if l = j then speedDerivative j u k else 0

theorem linear_smooth (i j k : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (linear i j k) u := by
  unfold linear
  apply (pair_smooth j i k hu).sub
  by_cases h : k = j
  · simp only [if_pos h]
    exact speedDerivative_smooth j i hu
  · simp only [if_neg h]
    exact contDiffAt_const

theorem quadratic_smooth (j k l : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (quadratic j k l) u := by
  unfold quadratic
  apply ContDiffAt.sub
  · by_cases h : k < l
    · simp only [if_pos h]
      exact pair_smooth j k l hu
    · simp only [if_neg h]
      exact contDiffAt_const
  · by_cases h : l = j
    · simp only [if_pos h]
      exact speedDerivative_smooth j k hu
    · simp only [if_neg h]
      exact contDiffAt_const

theorem linear_eq (i j : Family) (u : State) (W : Family → ℝ) :
    (∑ k, linear i j k u * W k) = (∑ k, pair j u i k * W k) - speedDerivative j u i * W j := by
  simp only [linear, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem quadratic_eq (j : Family) (u : State) (W : Family → ℝ) :
    (∑ k, ∑ l, quadratic j k l u * W k * W l) =
      (∑ k, ∑ l with k < l, pair j u k l * W k * W l) -
        (∑ k, speedDerivative j u k * W k) * W j := by
  simp only [quadratic, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_filter, Finset.sum_mul]

/-- The concrete right side of the equation to be commuted in the strip. -/
def weakSource (i j : Family) (U : Field) (X : Scalar) : Scalar :=
  Commuted.forcing (amplitude i U X) (spacing X) (fun k => linear i j k ∘ pulled U X)
    (fun k l => quadratic j k l ∘ pulled U X) (weak i U X)

theorem CharacteristicAt.weak_forcing (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) (hji : j ≠ i) :
    spacing X q * fderiv ℝ (weak i U X j) q (1,0) +
      gap i j U X q * fderiv ℝ (weak i U X j) q (0,1) = weakSource i j U X q := by
  unfold weakSource Commuted.forcing
  simp only [Function.comp_apply]
  rw [linear_eq i j _ (fun k => weak i U X k q), quadratic_eq j _ (fun k => weak i U X k q)]
  exact h.weak_eqn hu hji

/-- With smooth input the preceding identities hold in the precise form
needed to commute the transport equation to any finite order. -/
theorem CharacteristicAt.transport (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) (hji : j ≠ i)
    (hU : ContDiffAt ℝ ∞ U (graph X q)) (hX : ContDiffAt ℝ ∞ X q) :
    Commuted.EquationAt (spacing X) (gap i j U X) (weak i U X j) (weakSource i j U X) q := by
  have hg : ContDiffAt ℝ ∞ (graph X) q := contDiffAt_fst.prodMk hX
  have hf : ContDiffAt ℝ ∞ (pulled U X) q := hU.comp q hg
  constructor
  · exact (hX.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  · exact ((eigenvalue_smooth j hu.admissible).comp q hf).sub
      ((eigenvalue_smooth i hu.admissible).comp q hf)
  · rw [weak_eq hji]
    have hd := (hU.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0,1) : Point)))
    exact (((magnetosonicRow_smooth j hu.admissible).comp _ hU).clm_apply hd).comp q hg
  · have hsol : ∀ᶠ y in 𝓝 q, SolutionAt b U (graph X y) :=
      hg.continuousAt.eventually hu.near
    filter_upwards [h.near, hsol] with y hy hy'
    exact hy.weak_forcing hy' hji

/-- The differentiated equation in the physical chart, with smoothness and
the original four differential equations as its only analytic inputs. -/
theorem CharacteristicAt.commuted (h : CharacteristicAt i U X q)
    (hu : SolutionAt b U (graph X q)) (hji : j ≠ i)
    (hU : ContDiffAt ℝ ∞ U (graph X q)) (hX : ContDiffAt ℝ ∞ X q) (m : ℕ) :
    Crossing.source (Commuted.T m (weak i U X j)) q (spacing X q) (gap i j U X q) =
      Commuted.T m (weakSource i j U X) q -
        Commuted.remainder m (spacing X) (gap i j U X) (weak i U X j) q :=
  (h.transport hu hji hU hX).commuted m

end
end MHDFourCusp.MHD.PlaneEquations
