import MHDFourCusp.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Propagation of the magnetic constraint

We work in the Cartesian coordinates of the upstream development. One may
use local lifts in the two periodic variables. The evolution equations are
imposed in the interior of the development. At a closed endpoint of a
trajectory we only use continuity of the pressure and of the divergence
along the trajectory.

Writing the induction equation with an alternating flux makes its double
divergence vanish. The pressure equation then supplies the integrating
factor for the remaining transport equation.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD.Divergence

open Filter Set Topology
noncomputable section

abbrev Point := Cusp.Cartesian.Space 2
abbrev Field := Point → State
abbrev Scalar := Point → ℝ

def dt : Point := Cusp.Cartesian.e none
def dx (i : Fin 3) : Point := Cusp.Cartesian.e (some i)

def D (h : Point) (f : Scalar) (z : Point) : ℝ := fderiv ℝ f z h

def field (U : Field) (k : Slot) (z : Point) : ℝ := U z k

def spatial (U : Field) (z : Point) (i : Fin 3) : State := fderiv ℝ U z (dx i)

/-- Only the velocity, pressure, entropy and induction evolution equations
enter here. Imposing the constraint would make propagation circular. -/
def SolvesAt (U : Field) (z : Point) : Prop :=
  U z ∈ Ω ∧ residual (U z) (fderiv ℝ U z dt) (spatial U z) = 0

def divB (U : Field) (z : Point) : ℝ := ∑ i : Fin 3, D (dx i) (field U (mag i)) z

def flow (u : State) : Point := dt + ∑ j : Fin 3, u (v j) • dx j

theorem flow_time (u : State) : flow u none = 1 := by
  simp [flow, dt, dx, Cusp.Cartesian.e, Finset.sum_apply]

theorem flow_space (u : State) (i : Fin 3) : flow u (some i) = u (v i) := by
  simp [flow, dt, dx, Cusp.Cartesian.e, Finset.sum_apply, Pi.single_apply]

variable {U : Field} {z : Point} {f g : Scalar}

theorem physical_at (h : SolvesAt U z) (k : Slot) :
    physical (U z) (fderiv ℝ U z dt) (spatial U z) k = 0 := by
  rw [physical_eq h.1, h.2]
  exact mul_zero _

theorem D_flow (U : Field) (z : Point) (f : Scalar) :
    D (flow (U z)) f z = D dt f z + ∑ i : Fin 3, U z (v i) * D (dx i) f z := by
  simp only [flow, D, map_add, map_sum, map_smul, smul_eq_mul]

theorem field_diff (h : DifferentiableAt ℝ U z) (k : Slot) :
    DifferentiableAt ℝ (field U k) z :=
  (coord k).differentiableAt.comp z h

theorem field_smooth (h : ContDiffAt ℝ 2 U z) (k : Slot) :
    ContDiffAt ℝ 2 (field U k) z :=
  (coord k).contDiff.contDiffAt.comp z h

theorem D_field (h : DifferentiableAt ℝ U z) (k : Slot) (a : Point) :
    D a (field U k) z = fderiv ℝ U z a k := by
  exact DFunLike.congr_fun ((coord k).hasFDerivAt.comp z h.hasFDerivAt).fderiv a

theorem D_diff (h : ContDiffAt ℝ 2 f z) (a : Point) :
    DifferentiableAt ℝ (D a f) z :=
  ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
    (differentiableAt_const a)

theorem D_comm (h : ContDiffAt ℝ 2 f z) (a b : Point) :
    D a (D b f) z = D b (D a f) z := by
  have hd := ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have he (a b : Point) : D a (D b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    simpa [D] using DFunLike.congr_fun (hd.clm_apply (hasFDerivAt_const b z)).fderiv a
  rw [he, he, h.isSymmSndFDerivAt (by simp) a b]

theorem D_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Point) :
    D a (fun w => f w + g w) z = D a f z + D a g z := by
  simp only [D, fderiv_add hf hg, ContinuousLinearMap.add_apply]

theorem D_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Point) :
    D a (fun w => f w - g w) z = D a f z - D a g z := by
  simp only [D, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]

theorem D_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Point) :
    D a (fun w => f w * g w) z = f z * D a g z + g z * D a f z := by
  simp only [D, fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem D_sum {F : Fin 3 → Scalar} (h : ∀ i, DifferentiableAt ℝ (F i) z) (a : Point) :
    D a (fun w => ∑ i : Fin 3, F i w) z = ∑ i : Fin 3, D a (F i) z := by
  simp only [D, fderiv_sum (fun i _ => h i), ContinuousLinearMap.sum_apply]

theorem divB_eq (h : DifferentiableAt ℝ U z) :
    divB U z = ∑ i : Fin 3, spatial U z i (mag i) := by
  simp only [divB, D_field h, spatial]

theorem divB_diff (h : ContDiffAt ℝ 2 U z) : DifferentiableAt ℝ (divB U) z :=
  DifferentiableAt.sum fun i _ => D_diff (field_smooth h (mag i)) (dx i)

/-- The flux of Bᵢ in direction j in the conservative part of induction. -/
def flux (U : Field) (j i : Fin 3) (z : Point) : ℝ :=
  field U (v j) z * field U (mag i) z - field U (mag j) z * field U (v i) z

theorem flux_swap (U : Field) (j i : Fin 3) :
    flux U j i = fun w => -flux U i j w := by
  funext w
  unfold flux
  ring

theorem flux_smooth (h : ContDiffAt ℝ 2 U z) (j i : Fin 3) :
    ContDiffAt ℝ 2 (flux U j i) z :=
  ((field_smooth h (v j)).mul (field_smooth h (mag i))).sub
    ((field_smooth h (mag j)).mul (field_smooth h (v i)))

theorem D_flux (h : DifferentiableAt ℝ U z) (j i : Fin 3) :
    D (dx j) (flux U j i) z =
      U z (v j) * spatial U z j (mag i) + U z (mag i) * spatial U z j (v j) -
      (U z (mag j) * spatial U z j (v i) + U z (v i) * spatial U z j (mag j)) := by
  unfold flux
  rw [D_sub ((field_diff h _).mul (field_diff h _)) ((field_diff h _).mul (field_diff h _)),
    D_mul (field_diff h _) (field_diff h _), D_mul (field_diff h _) (field_diff h _)]
  simp only [D_field h, field, spatial]

def fluxDiv (U : Field) (i : Fin 3) (z : Point) : ℝ :=
  ∑ j : Fin 3, D (dx j) (flux U j i) z

theorem fluxDiv_diff (h : ContDiffAt ℝ 2 U z) (i : Fin 3) :
    DifferentiableAt ℝ (fluxDiv U i) z :=
  DifferentiableAt.sum fun j _ => D_diff (flux_smooth h j i) (dx j)

/-- The term vᵢ div B must be kept until the constraint has been proved. -/
theorem induction_conservative (h : DifferentiableAt ℝ U z) (hs : SolvesAt U z) (i : Fin 3) :
    D dt (field U (mag i)) z + fluxDiv U i z + field U (v i) z * divB U z = 0 := by
  have hi := physical_at hs (mag i)
  change material (U z) (fderiv ℝ U z dt) (spatial U z) (mag i) +
    U z (mag i) * divV (spatial U z) - magneticDerivative (U z) (spatial U z) (v i) = 0 at hi
  rw [← hi, D_field h, divB_eq h]
  simp only [fluxDiv, D_flux h, field, material, divV, magneticDerivative,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem D_neg (f : Scalar) (a : Point) (z : Point) :
    D a (fun w => -f w) z = -D a f z := by
  simp only [D, fderiv_neg, ContinuousLinearMap.neg_apply]

/-- Interchanging i and j changes the sign of the flux and leaves its
second derivative unchanged. -/
theorem double_div_zero (h : ContDiffAt ℝ 2 U z) :
    (∑ i : Fin 3, D (dx i) (fluxDiv U i) z) = 0 := by
  have expand (i : Fin 3) :
      D (dx i) (fluxDiv U i) z = ∑ j : Fin 3, D (dx i) (D (dx j) (flux U j i)) z :=
    D_sum (fun j => D_diff (flux_smooth h j i) (dx j)) (dx i)
  simp only [expand]
  let G := fun i j => D (dx i) (D (dx j) (flux U j i)) z
  have swap (i j : Fin 3) : G i j = -G j i := by
    dsimp only [G]
    rw [D_comm (flux_smooth h j i), flux_swap U j i]
    have he : D (dx i) (fun w => -flux U i j w) = fun w => -D (dx i) (flux U i j) w :=
      funext fun w => D_neg _ _ _
    rw [he, D_neg]
  have cancel : (∑ i, ∑ j, G i j) = -(∑ i, ∑ j, G i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => swap i j
  change (∑ i, ∑ j, G i j) = 0
  linarith

theorem induction_derivative (h : ContDiffAt ℝ 2 U z)
    (hs : ∀ᶠ w in 𝓝 z, SolvesAt U w) (i : Fin 3) :
    D dt (D (dx i) (field U (mag i))) z + D (dx i) (fluxDiv U i) z +
      (U z (v i) * D (dx i) (divB U) z + divB U z * spatial U z i (v i)) = 0 := by
  have eq : (fun w => D dt (field U (mag i)) w + fluxDiv U i w +
      field U (v i) w * divB U w) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [hs, h.eventually (by simp)] with w hw hw'
    exact induction_conservative (hw'.differentiableAt (by decide)) hw i
  have hd : D (dx i) (fun w => D dt (field U (mag i)) w + fluxDiv U i w +
      field U (v i) w * divB U w) z = 0 := by
    rw [D, eq.fderiv_eq, fderiv_const]
    rfl
  have ht := D_diff (field_smooth h (mag i)) dt
  have hx := fluxDiv_diff h i
  have hv := field_diff (h.differentiableAt (by decide)) (v i)
  have hb := divB_diff h
  rw [D_add (ht.add hx) (hv.mul hb), D_add ht hx, D_mul hv hb,
    D_comm (field_smooth h (mag i)) (dx i) dt, D_field (h.differentiableAt (by decide))] at hd
  exact hd

/-- The magnetic divergence satisfies Dₜ d = −(div v) d.
The evolution equations hold in a neighborhood because the induction
equation is differentiated there. -/
theorem transport (h : ContDiffAt ℝ 2 U z) (hs : ∀ᶠ w in 𝓝 z, SolvesAt U w) :
    D (flow (U z)) (divB U) z = -(divV (spatial U z)) * divB U z := by
  have ht : D dt (divB U) z = ∑ i : Fin 3, D dt (D (dx i) (field U (mag i))) z :=
    D_sum (fun i => D_diff (field_smooth h (mag i)) (dx i)) dt
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => induction_derivative h hs i)
  simp only [Finset.sum_add_distrib, double_div_zero h, add_zero, Finset.sum_const_zero,
    ← ht, ← Finset.mul_sum] at he
  rw [D_flow]
  unfold divV
  linarith

/-- The pressure equation provides an integrating factor using only the
primitive variables. -/
theorem pressure_transport (h : DifferentiableAt ℝ U z) (hs : SolvesAt U z) :
    D (flow (U z)) (field U p) z = -(gamma * U z p) * divV (spatial U z) := by
  have hp := physical_at hs p
  change (gamma * U z p)⁻¹ * material (U z) (fderiv ℝ U z dt) (spatial U z) p +
    divV (spatial U z) = 0 at hp
  have hne := (mul_pos gamma_pos (show 0 < U z p from hs.1)).ne'
  have he := congrArg (fun a => (gamma * U z p) * a) hp
  simp only [mul_add, mul_inv_cancel_left₀ hne, mul_zero] at he
  rw [D_flow]
  simp only [D_field h]
  change material (U z) (fderiv ℝ U z dt) (spatial U z) p = _
  rw [neg_mul, eq_neg_iff_add_eq_zero]
  exact he

/-- Since γ = 5/3, multiplying the divergence by p^(−3/5) removes
the coefficient div v. -/
def invariant (U : Field) (z : Point) : ℝ := divB U z * (U z p) ^ (-3 / 5 : ℝ)

variable {γ : ℝ → Point} {s : ℝ}

theorem invariant_along (h : ContDiffAt ℝ 2 U (γ s))
    (hs : ∀ᶠ w in 𝓝 (γ s), SolvesAt U w) (hc : HasDerivAt γ (flow (U (γ s))) s) :
    HasDerivAt (invariant U ∘ γ) 0 s := by
  have hv : HasDerivAt (divB U ∘ γ)
      (-(divV (spatial U (γ s))) * divB U (γ s)) s := by
    rw [← transport h hs]
    exact (divB_diff h).hasFDerivAt.comp_hasDerivAt s hc
  have hp : HasDerivAt (field U p ∘ γ)
      (-(gamma * U (γ s) p) * divV (spatial U (γ s))) s := by
    rw [← pressure_transport (h.differentiableAt (by decide)) hs.self_of_nhds]
    exact (field_diff (h.differentiableAt (by decide)) p).hasFDerivAt.comp_hasDerivAt s hc
  have hne := (show 0 < U (γ s) p from hs.self_of_nhds.1).ne'
  refine (hv.mul (hp.rpow_const (p := (-3 / 5 : ℝ)) (Or.inl hne))).congr_deriv ?_
  simp only [Function.comp_apply, field, Real.rpow_sub_one hne, gamma]
  field_simp
  ring

/-- Along a material path whose endpoints may lie on a time slice, the
equation and two derivatives are only used at interior points. -/
theorem invariant_eq {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 U (γ t))
    (hs : ∀ t ∈ Ioo a b, ∀ᶠ w in 𝓝 (γ t), SolvesAt U w)
    (hc : ∀ t ∈ Ioo a b, HasDerivAt γ (flow (U (γ t))) t)
    (hu : ∀ t ∈ Icc a b, U (γ t) ∈ Ω)
    (hd : ContinuousOn (divB U ∘ γ) (Icc a b))
    (hp : ContinuousOn (field U p ∘ γ) (Icc a b)) :
    invariant U (γ b) = invariant U (γ a) := by
  rcases hab.eq_or_lt with he | hlt
  · rw [he]
  have hi : ContinuousOn (invariant U ∘ γ) (Icc a b) :=
    hd.mul (hp.rpow_const fun t ht => Or.inl (show 0 < U (γ t) p from hu t ht).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hlt hi
    (fun t ht => invariant_along (h t ht) (hs t ht) (hc t ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- The solution starts on the original slice with vanishing divergence.
No boundary value is needed at the upper end of the material path. -/
theorem propagate {T : ℝ}
    (h : ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 U (γ t))
    (hs : ∀ t ∈ Ioo 0 T, ∀ᶠ w in 𝓝 (γ t), SolvesAt U w)
    (hc : ∀ t ∈ Ioo 0 T, HasDerivAt γ (flow (U (γ t))) t)
    (hu : ∀ t ∈ Icc 0 T, U (γ t) ∈ Ω)
    (hd : ContinuousOn (divB U ∘ γ) (Icc 0 T))
    (hp : ContinuousOn (field U p ∘ γ) (Icc 0 T))
    (h₀ : divB U (γ 0) = 0) :
    ∀ t ∈ Icc 0 T, divB U (γ t) = 0 := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  have he := invariant_eq ht.1 (fun s hs' => h s (hsub' hs'))
    (fun s hs' => hs s (hsub' hs')) (fun s hs' => hc s (hsub' hs'))
    (fun s hs' => hu s (hsub hs')) (hd.mono hsub) (hp.mono hsub)
  rw [invariant, invariant, h₀, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right
    (Real.rpow_pos_of_pos (show 0 < U (γ t) p from hu t ht) _).ne'

/-- Extract the trace of the spatial magnetic block of the spacetime
derivative. This is a continuous linear functional on the space of jets. -/
def magneticTrace : (Point →L[ℝ] State) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (coord (mag i)).comp (ContinuousLinearMap.apply ℝ State (dx i))

theorem magneticTrace_eq (h : DifferentiableAt ℝ U z) :
    magneticTrace (fderiv ℝ U z) = divB U z := by
  rw [divB_eq h, magneticTrace, ContinuousLinearMap.sum_apply]
  rfl

theorem divB_continuous (h : ContDiffAt ℝ 1 U z) : ContinuousAt (divB U) z := by
  have hc := magneticTrace.continuous.continuousAt.comp
    (h.fderiv_right (m := 0) (by decide)).continuousAt
  apply hc.congr
  filter_upwards [h.eventually (by simp)] with y hy
  exact magneticTrace_eq (hy.differentiableAt le_rfl)

/-- Closure under convergence of first derivatives. Only pointwise
convergence at the requested point is needed. -/
theorem divB_limit {V : ℕ → Field}
    (h : DifferentiableAt ℝ U z) (hV : ∀ n, DifferentiableAt ℝ (V n) z)
    (hC : Tendsto (fun n => fderiv ℝ (V n) z) atTop (𝓝 (fderiv ℝ U z)))
    (hzero : ∀ n, divB (V n) z = 0) :
    divB U z = 0 := by
  have ht := (magneticTrace.continuous.tendsto _).comp hC
  simp only [Function.comp_def, magneticTrace_eq h, magneticTrace_eq (hV _), hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- In particular a C¹ limit of constrained solutions on a common
Cartesian region satisfies the magnetic constraint there. -/
theorem closed_under_C1 {A : Set Point} {V : ℕ → Field}
    (h : ∀ z ∈ A, DifferentiableAt ℝ U z)
    (hV : ∀ n, ∀ z ∈ A, DifferentiableAt ℝ (V n) z)
    (hC : TendstoUniformlyOn (fun n => fderiv ℝ (V n)) (fderiv ℝ U) atTop A)
    (hzero : ∀ n, ∀ z ∈ A, divB (V n) z = 0) :
    ∀ z ∈ A, divB U z = 0 :=
  fun z hz => divB_limit (h z hz) (fun n => hV n z hz) (hC.tendsto_at hz)
    (fun n => hzero n z hz)

/-- On the initial slice the divergence only involves derivatives of the
prescribed spatial datum. -/
def datumDiv (U₀ : Cusp.Strip.Point 2 → State) (x : Cusp.Strip.Point 2) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ U₀ x (Pi.single i (1 : ℝ)) (mag i)

theorem divB_initial {U₀ : Cusp.Strip.Point 2 → State} {x : Cusp.Strip.Point 2}
    (hu : DifferentiableAt ℝ U (Cusp.Cartesian.spatial 2 x))
    (hdata : U ∘ Cusp.Cartesian.spatial 2 = U₀) :
    divB U (Cusp.Cartesian.spatial 2 x) = datumDiv U₀ x := by
  rw [divB_eq hu, datumDiv, ← hdata, (hu.hasFDerivAt.comp x
    (Cusp.Cartesian.spatial 2).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Cusp.Cartesian.spatial_single, spatial, dx]

/-- A material curve starting on the given Cauchy slice inherits the
constraint there. The endpoints require only C¹ regularity. -/
theorem propagate_from_initial {T : ℝ} (hT : 0 ≤ T)
    {U₀ : Cusp.Strip.Point 2 → State} {x : Cusp.Strip.Point 2}
    (hdata : U ∘ Cusp.Cartesian.spatial 2 = U₀)
    (hzero : datumDiv U₀ x = 0)
    (hstart : γ 0 = Cusp.Cartesian.spatial 2 x)
    (hpath : ContinuousOn γ (Icc 0 T))
    (hc : ∀ t ∈ Ioo 0 T, HasDerivAt γ (flow (U (γ t))) t)
    (hu : ∀ t ∈ Icc 0 T, U (γ t) ∈ Ω)
    (h₁ : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 U (γ t))
    (h₂ : ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 U (γ t))
    (hs : ∀ t ∈ Ioo 0 T, ∀ᶠ w in 𝓝 (γ t), SolvesAt U w) :
    ∀ t ∈ Icc 0 T, divB U (γ t) = 0 := by
  apply propagate h₂ hs hc hu
  · exact fun t ht => (divB_continuous (h₁ t ht)).comp_continuousWithinAt (hpath t ht)
  · exact fun t ht => (field_diff ((h₁ t ht).differentiableAt le_rfl) p).continuousAt
      |>.comp_continuousWithinAt (hpath t ht)
  · have h := h₁ 0 ⟨le_rfl, hT⟩
    rw [hstart] at h ⊢
    rw [divB_initial (h.differentiableAt le_rfl) hdata, hzero]

end
end MHDFourCusp.MHD.Divergence

