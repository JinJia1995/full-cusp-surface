import BranchSystem
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The symmetric system for ideal compressible MHD

We verify the upstream system assumptions for the eight evolution equations
in §1, with permeability one and adiabatic exponent 5/3. The induction is
an independent vector in the state. The equation div B = 0 is a constraint
on the Cauchy data, not a restriction on the arguments of the symmetrizer.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD
open scoped ContDiff
noncomputable section

/-- The slots are pressure, velocity, magnetic induction and entropy, in this order. -/
abbrev Slot := Unit ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit
abbrev State := EuclideanSpace ℝ Slot

def p : Slot := .inl ()
def v (i : Fin 3) : Slot := .inr (.inl i)
def mag (i : Fin 3) : Slot := .inr (.inr (.inl i))
def S : Slot := .inr (.inr (.inr ()))

def Ω : Set State := {u | 0 < u p}

def gamma : ℝ := 5 / 3

def rho (u : State) : ℝ := (u p * Real.exp (-u S)) ^ (3 / 5 : ℝ)

abbrev Row := State →L[ℝ] ℝ

def coord (i : Slot) : Row := EuclideanSpace.proj i

@[simp] theorem coord_apply (i : Slot) (u : State) : coord i u = u i := rfl

theorem domain_open : IsOpen Ω := isOpen_lt continuous_const (coord p).continuous

theorem gamma_pos : 0 < gamma := by unfold gamma; norm_num

theorem rho_pos {u : State} (hu : u ∈ Ω) : 0 < rho u :=
  Real.rpow_pos_of_pos (mul_pos (show 0 < u p from hu) (Real.exp_pos _)) _

theorem coord_smooth (i : Slot) (u : State) : ContDiffAt ℝ ∞ (fun w : State => w i) u :=
  (coord i).contDiff.contDiffAt

theorem rho_smooth {u : State} (hu : u ∈ Ω) : ContDiffAt ℝ ∞ rho u :=
  ((coord_smooth p u).mul (coord_smooth S u).neg.exp).rpow_const_of_ne
    (mul_pos (show 0 < u p from hu) (Real.exp_pos _)).ne'

/-- The diagonal entries of the time matrix. -/
def weight (u : State) : Slot → ℝ
  | .inl _ => (gamma * u p)⁻¹
  | .inr (.inl _) => rho u
  | .inr (.inr _) => 1

theorem weight_pos {u : State} (hu : u ∈ Ω) (i : Slot) : 0 < weight u i := by
  rcases i with _ | i | i
  · exact inv_pos.mpr (mul_pos gamma_pos hu)
  · exact rho_pos hu
  · exact one_pos

theorem weight_smooth {u : State} (hu : u ∈ Ω) (i : Slot) :
    ContDiffAt ℝ ∞ (fun w => weight w i) u := by
  rcases i with _ | i | i
  · exact (contDiffAt_const.mul (coord_smooth p u)).inv
      (mul_pos gamma_pos (show 0 < u p from hu)).ne'
  · exact rho_smooth hu
  · exact contDiffAt_const

def metric (u : State) : Cusp.LocalEnergy.Form State :=
  ∑ i : Slot, weight u i • (coord i).smulRight (coord i)

theorem metric_smooth {u : State} (hu : u ∈ Ω) : ContDiffAt ℝ ∞ metric u :=
  ContDiffAt.sum fun i _ => (weight_smooth hu i).smul contDiffAt_const

theorem metric_apply (u z w : State) :
    metric u z w = ∑ i : Slot, weight u i * (z i * w i) := by
  simp only [metric, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, coord_apply]

theorem metric_pos {u : State} (hu : u ∈ Ω) (z : State) (hz : z ≠ 0) : 0 < metric u z z := by
  have : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (PiLp.ext h)
  obtain ⟨i, hi⟩ := this
  rw [metric_apply]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (weight_pos hu k).le (mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (weight_pos hu i) (mul_self_pos.mpr hi)⟩

theorem metric_comm (u z w : State) : metric u z w = metric u w z := by
  rw [metric_apply, metric_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (z i)]

theorem metric_blocks (u z w : State) :
    metric u z w = (gamma * u p)⁻¹ * (z p * w p) +
      ((∑ i : Fin 3, rho u * (z (v i) * w (v i))) +
        ((∑ i : Fin 3, z (mag i) * w (mag i)) + z S * w S)) := by
  rw [metric_apply]
  simp only [Slot, Fintype.sum_sum_type, Fintype.sum_unique, weight, one_mul]
  rfl

/-- Assemble the eight rows into a continuous linear map. -/
def ofRows : (Slot → Row) →L[ℝ] (State →L[ℝ] State) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi a)
    map_add' := by intros; apply ContinuousLinearMap.ext; intro; apply PiLp.ext; intro; rfl
    map_smul' := by intros; apply ContinuousLinearMap.ext; intro; apply PiLp.ext; intro; rfl }

theorem ofRows_apply (a : Slot → Row) (z : State) (i : Slot) :
    ofRows a z i = a i z := rfl

/-- Differential of the total pressure p + |B|²/2. -/
def total (u : State) : Row := coord p + ∑ k : Fin 3, u (mag k) • coord (mag k)

theorem total_apply (u z : State) : total u z = z p + ∑ k, u (mag k) * z (mag k) := by
  simp only [total, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, coord_apply]

theorem total_smooth (u : State) : ContDiffAt ℝ ∞ total u :=
  contDiffAt_const.add (ContDiffAt.sum fun k _ => (coord_smooth (mag k) u).smul contDiffAt_const)

/-- Remove the common material transport speed from the normalized symbol.
The two magnetic blocks are written separately to keep their signs visible. -/
def couplingRows (j : Fin 3) (u : State) : Slot → Row
  | .inl _ => (gamma * u p) • coord (v j)
  | .inr (.inl i) => (rho u)⁻¹ •
      ((if i = j then total u else 0) - u (mag j) • coord (mag i))
  | .inr (.inr (.inl i)) => u (mag i) • coord (v j) - u (mag j) • coord (v i)
  | .inr (.inr (.inr _)) => 0

def coupling (j : Fin 3) (u : State) : State →L[ℝ] State := ofRows (couplingRows j u)

/-- Coefficient multiplying the derivative in direction j, after division by A₀. -/
def symbol (j : Fin 3) (u : State) : State →L[ℝ] State :=
  u (v j) • ContinuousLinearMap.id ℝ State + coupling j u

theorem coupling_pressure (j : Fin 3) (u z : State) :
    coupling j u z p = gamma * u p * z (v j) := rfl

theorem coupling_velocity (i j : Fin 3) (u z : State) :
    coupling j u z (v i) =
    (rho u)⁻¹ * ((if i = j then total u z else 0) - u (mag j) * z (mag i)) := by
  simp only [coupling, ofRows_apply, v, couplingRows]
  split <;> rfl

theorem coupling_magnetic (i j : Fin 3) (u z : State) :
    coupling j u z (mag i) = u (mag i) * z (v j) - u (mag j) * z (v i) := rfl

theorem coupling_entropy (j : Fin 3) (u z : State) : coupling j u z S = 0 := rfl

theorem symbol_apply (j : Fin 3) (u z : State) (i : Slot) :
    symbol j u z i = u (v j) * z i + coupling j u z i := rfl

theorem coupling_smooth (j : Fin 3) {u : State} (hu : u ∈ Ω) :
    ContDiffAt ℝ ∞ (coupling j) u := by
  apply ofRows.contDiff.contDiffAt.comp u (f := couplingRows j)
  apply contDiffAt_pi.mpr
  rintro (_ | i | i | _)
  · exact (contDiffAt_const.mul (coord_smooth p u)).smul contDiffAt_const
  · refine ((rho_smooth hu).inv (rho_pos hu).ne').smul
      (ContDiffAt.sub ?_ ((coord_smooth (mag j) u).smul contDiffAt_const))
    by_cases h : i = j
    · simp only [h, if_true]
      exact total_smooth u
    · simp only [h, if_false]
      exact contDiffAt_const
  · exact ((coord_smooth (mag i) u).smul contDiffAt_const).sub
      ((coord_smooth (mag j) u).smul contDiffAt_const)
  · exact contDiffAt_const

theorem symbol_smooth (j : Fin 3) {u : State} (hu : u ∈ Ω) :
    ContDiffAt ℝ ∞ (symbol j) u :=
  ((coord_smooth (v j) u).smul contDiffAt_const).add (coupling_smooth j hu)

/-- The two pressure terms and the two magnetic terms in the bilinear flux. -/
theorem coupling_flux (j : Fin 3) {u : State} (hu : u ∈ Ω) (z w : State) :
    metric u (coupling j u z) w =
    z (v j) * total u w + w (v j) * total u z -
      u (mag j) * (∑ i : Fin 3, (z (mag i) * w (v i) + z (v i) * w (mag i))) := by
  have hp : gamma * u p ≠ 0 := (mul_pos gamma_pos (show 0 < u p from hu)).ne'
  have hr := (rho_pos hu).ne'
  rw [metric_blocks]
  simp only [coupling_pressure, coupling_velocity, coupling_magnetic, coupling_entropy,
    ← mul_assoc, inv_mul_cancel₀ hp, mul_inv_cancel₀ hr, one_mul, zero_mul, add_zero]
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib]
  rw [total_apply u w]
  simp only [mul_add, Finset.mul_sum]
  ring_nf

theorem coupling_adj (j : Fin 3) {u : State} (hu : u ∈ Ω) (z w : State) :
    metric u (coupling j u z) w = metric u z (coupling j u w) := by
  rw [metric_comm u z, coupling_flux j hu, coupling_flux j hu,
    add_comm (z (v j) * total u w)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

theorem symbol_adj (j : Fin 3) {u : State} (hu : u ∈ Ω) (z w : State) :
    metric u (symbol j u z) w = metric u z (symbol j u w) := by
  simp only [symbol, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, coupling_adj j hu]

def longitudinal := symbol 0

def transverse (i : Fin 2) := symbol i.succ

/-- The system hypothesis of the upstream construction holds on every open
state neighborhood on which pressure is positive. -/
theorem symmetric_on {W : Set State} (hw : IsOpen W) (hp : W ⊆ Ω) :
    Cusp.Branch.Symmetric longitudinal transverse metric W where
  domain := hw
  metric := fun _ hu => (metric_smooth (hp hu)).of_le (by simp)
  positive := fun _ hu => metric_pos (hp hu)
  symmetry := fun u _ => metric_comm u
  longitudinal := fun _ hu => symbol_smooth 0 (hp hu)
  transverse := fun i _ hu => symbol_smooth i.succ (hp hu)
  adjA := fun _ hu => symbol_adj 0 (hp hu)
  adjD := fun i _ hu => symbol_adj i.succ (hp hu)

theorem symmetric : Cusp.Branch.Symmetric longitudinal transverse metric Ω :=
  symmetric_on domain_open (Set.Subset.refl Ω)

/-- Package the eight primitive quantities without choosing a numeric ordering
of the components within the two vector blocks. -/
def primitive (P : ℝ) (V H : Fin 3 → ℝ) (s : ℝ) : State :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm (fun i : Slot => match i with
    | .inl _ => P
    | .inr (.inl j) => V j
    | .inr (.inr (.inl j)) => H j
    | .inr (.inr (.inr _)) => s)

@[simp] theorem primitive_p (P : ℝ) (V H : Fin 3 → ℝ) (s : ℝ) :
    primitive P V H s p = P := rfl

@[simp] theorem primitive_v (P : ℝ) (V H : Fin 3 → ℝ) (s : ℝ) (j : Fin 3) :
    primitive P V H s (v j) = V j := rfl

@[simp] theorem primitive_mag (P : ℝ) (V H : Fin 3 → ℝ) (s : ℝ) (j : Fin 3) :
    primitive P V H s (mag j) = H j := rfl

@[simp] theorem primitive_S (P : ℝ) (V H : Fin 3 → ℝ) (s : ℝ) :
    primitive P V H s S = s := rfl

/-- The variables τ and d are the time derivative and the three spatial
derivatives of the state at one point. -/
def material (u τ : State) (d : Fin 3 → State) (i : Slot) : ℝ :=
  τ i + ∑ j, u (v j) * d j i

def divV (d : Fin 3 → State) : ℝ := ∑ j, d j (v j)

def magneticDerivative (u : State) (d : Fin 3 → State) (i : Slot) : ℝ :=
  ∑ j, u (mag j) * d j i

/-- The four lines of the physical evolution equations, prior to normalization.
Here the total pressure derivative in direction i is
`d i p + ∑ k, u (mag k) * d i (mag k)` by `total_apply`. -/
def physical (u τ : State) (d : Fin 3 → State) : Slot → ℝ
  | .inl _ => (gamma * u p)⁻¹ * material u τ d p + divV d
  | .inr (.inl i) => rho u * material u τ d (v i) + total u (d i) -
      magneticDerivative u d (mag i)
  | .inr (.inr (.inl i)) => material u τ d (mag i) + u (mag i) * divV d -
      magneticDerivative u d (v i)
  | .inr (.inr (.inr _)) => material u τ d S

def residual (u τ : State) (d : Fin 3 → State) : State :=
  τ + ∑ j, symbol j u (d j)

theorem residual_split (u τ : State) (d : Fin 3 → State) :
    residual u τ d = τ + longitudinal u (d 0) + ∑ j : Fin 2, transverse j u (d j.succ) := by
  rw [residual, Fin.sum_univ_succ, add_assoc]
  rfl

theorem residual_apply (u τ : State) (d : Fin 3 → State) (i : Slot) :
    residual u τ d i = material u τ d i + ∑ j, coupling j u (d j) i := by
  change coord i (τ + ∑ j, symbol j u (d j)) = _
  rw [map_add, map_sum]
  simp only [material, coord_apply, symbol_apply, Finset.sum_add_distrib, add_assoc]

theorem physical_eq {u : State} (hu : u ∈ Ω) (τ : State) (d : Fin 3 → State) (k : Slot) :
    physical u τ d k = weight u k * residual u τ d k := by
  have hp : gamma * u p ≠ 0 := (mul_pos gamma_pos (show 0 < u p from hu)).ne'
  have hr := (rho_pos hu).ne'
  rw [residual_apply]
  rcases k with _ | i | i | _
  · change (gamma * u p)⁻¹ * material u τ d p + divV d =
      (gamma * u p)⁻¹ * (material u τ d p + ∑ j, coupling j u (d j) p)
    simp only [coupling_pressure, divV, mul_add, Finset.mul_sum, inv_mul_cancel_left₀ hp]
  · change rho u * material u τ d (v i) + total u (d i) - magneticDerivative u d (mag i) =
      rho u * (material u τ d (v i) + ∑ j, coupling j u (d j) (v i))
    simp only [coupling_velocity, magneticDerivative, mul_add, Finset.mul_sum,
      mul_inv_cancel_left₀ hr, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, add_sub_assoc]
  · change material u τ d (mag i) + u (mag i) * divV d - magneticDerivative u d (v i) =
      1 * (material u τ d (mag i) + ∑ j, coupling j u (d j) (mag i))
    simp only [one_mul, coupling_magnetic, divV, magneticDerivative, Finset.mul_sum,
      Finset.sum_sub_distrib, add_sub_assoc]
  · change material u τ d S = 1 * (material u τ d S + ∑ j, coupling j u (d j) S)
    simp only [one_mul, coupling_entropy, Finset.sum_const_zero, add_zero]

/-- The normalized upstream equation is equivalent to all eight physical
evolution equations, pointwise on the positive-pressure region. -/
theorem equations_iff {u : State} (hu : u ∈ Ω) (τ : State) (d : Fin 3 → State) :
    τ + longitudinal u (d 0) + (∑ j : Fin 2, transverse j u (d j.succ)) = 0 ↔
      ∀ k, physical u τ d k = 0 := by
  rw [← residual_split]
  constructor
  · intro h k
    rw [physical_eq hu, h]
    exact mul_zero _
  · intro h
    apply PiLp.ext
    intro k
    have he := h k
    rw [physical_eq hu] at he
    exact (mul_eq_zero.mp he).resolve_left (weight_pos hu k).ne'

/-- The covector normal to x = Φ(t,a,y), with q = ∇ᵧΦ. -/
def graphNormal (q : Fin 2 → ℝ) : Fin 3 → ℝ := Fin.cases 1 (fun i => -q i)

def directional (u : State) (n : Fin 3 → ℝ) : State →L[ℝ] State :=
  ∑ j, n j • symbol j u

/-- The upstream pencil is the physical symbol in the non-unit normal direction. -/
theorem pencil_eq (u : State) (q : Fin 2 → ℝ) :
    Cusp.Branch.pencil longitudinal transverse (u, q) = directional u (graphNormal q) := by
  rw [directional, Fin.sum_univ_succ]
  simp only [Cusp.Branch.pencil, longitudinal, transverse, graphNormal, Fin.cases_zero,
    Fin.cases_succ, one_smul, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_smul (q i) (symbol i.succ u)).symm

theorem pencil_smooth (u : State) (hu : u ∈ Ω) (q : Fin 2 → ℝ) :
    ContDiffAt ℝ ∞ (Cusp.Branch.pencil longitudinal transverse) (u, q) :=
  symmetric.pencil_smooth (u, q) hu

end
end MHDFourCusp.MHD

