import Column
import Inverse

/-!
# Solving for one label derivative in Section 8

The input equations are the unprojected V equation and the compatibility
equation for W. We differentiate the defining scalar along transverse
curves, project the V equation and invert on the fixed label hyperplane.
All tangential derivatives of H = (V,W) then carry the spacing J.
-/

namespace Cusp.Normal
open Cusp.Column

noncomputable section

abbrev State (ι E : Type*) := E × (ι → E)
abbrev Geometry (ι : Type*) := ℝ × (ι → ℝ)

/-- Values and coefficient derivatives at the graph point in addition
to those recorded in Column.Coeff. -/
structure Model (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  W : ι → E
  RU : E →L[ℝ] E
  L : E →L[ℝ] ℝ
  MU : E →L[ℝ] E →L[ℝ] E
  DU : ι → E →L[ℝ] E →L[ℝ] E

/-- The time, label and transverse derivatives of H, together with the
transverse derivatives of (ΔJ,K). The plane spacing has zero y derivative. -/
structure Jet (ι E : Type*) where
  t : State ι E
  a : State ι E
  y : ι → State ι E
  g : ι → Geometry ι
  σa : ℝ
  σy : ι → ℝ

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chosen constant comes from the projected normal matrix before
the shift. No reciprocal of the spacing occurs in these hypotheses. -/
structure Gap (c : Coeff ι E) where
  unit : c.ℓ c.R = 1
  δ : ℝ
  positive : 0 < δ
  lower : ∀ v : LinearMap.ker c.ℓ.toLinearMap, δ * ‖v‖ ≤ ‖c.P (c.M v)‖
  small : |c.J * c.σ| ≤ δ / 2

namespace Gap
variable {c : Coeff ι E} (h : Gap c)

abbrev Space (c : Coeff ι E) := LinearMap.ker c.ℓ.toLinearMap

def base : Space c →ₗ[ℝ] Space c :=
  Inverse.restricted c.ℓ.toLinearMap c.R c.M.toLinearMap h.unit

def project : E →ₗ[ℝ] Space c :=
  c.P.toLinearMap.codRestrict (Space c) (fun v => c.P_range h.unit v)

variable [FiniteDimensional ℝ E]

/-- The map A on ker ℓ and its inverse. -/
def iso : Space c ≃ₗ[ℝ] Space c :=
  LinearEquiv.ofBijective (Inverse.shifted h.base (c.J * c.σ))
    (Inverse.shifted_bijective (A := h.base) h.positive h.lower h.small)

/-- Extend the inverse to the ambient space by first projecting its input.
This makes each separate term of the equation a linear expression in E. -/
def solve : E →ₗ[ℝ] E :=
  (Space c).subtype.comp (h.iso.symm.toLinearMap.comp h.project)

theorem solve_left (v : E) (hv : c.ℓ v = 0) :
    h.solve (c.P (c.M v) + (c.J * c.σ) • v) = v := by
  let w : Space c := ⟨v, hv⟩
  have hp : h.project (c.P (c.M v) + (c.J * c.σ) • v) = h.iso w := by
    apply Subtype.ext
    change c.P (c.P (c.M v) + (c.J * c.σ) • v) = c.P (c.M v) + (c.J * c.σ) • v
    rw [map_add, map_smul, c.P_fixed _ (c.P_range h.unit _), c.P_fixed _ hv]
  change (h.iso.symm (h.project _) : E) = v
  rw [hp, LinearEquiv.symm_apply_apply]

/-- Only the lower bound for PM enters the inverse estimate. -/
theorem solve_bound (b : E) : ‖h.solve b‖ ≤ (2 / h.δ) * ‖c.P b‖ := by
  obtain ⟨v, ⟨hv, hn⟩, _⟩ := Inverse.shifted_solve (A := h.base)
    h.positive h.lower h.small (h.project b)
  have he : h.iso v = h.project b := hv
  change ‖h.iso.symm (h.project b)‖ ≤ (2 / h.δ) * ‖h.project b‖
  rw [← he, LinearEquiv.symm_apply_apply, he]
  exact hn

end Gap

variable [Fintype ι]

/-- The complete source G_V from Section 4, with F = R + JV. -/
def sourceV (c : Coeff ι E) (q : Model ι E) : E :=
  let F := c.R + c.J • c.V
  let G := c.M c.V + ∑ i, c.D i (q.W i)
  q.RU G - (∑ i, q.L (q.W i) • c.Ri i) - q.L F • c.V -
    q.MU F c.V - (∑ i, q.DU i F (q.W i)) - ∑ i, c.D i (q.RU (q.W i))

def slope (c : Coeff ι E) (k : ι → ℝ) : E := ∑ j, k j • c.Ri j

def sigmaU (c : Coeff ι E) (q : Model ι E) (w : E) : ℝ :=
  -c.ℓ (q.MU w c.V + ∑ j, q.DU j w (q.W j))

def sigmaK (c : Coeff ι E) (k : ι → ℝ) : ℝ :=
  c.ℓ (∑ j, k j • c.C j c.V)

def sigmaH (c : Coeff ι E) (z : State ι E) : ℝ :=
  -c.ℓ (c.M z.1 + ∑ j, c.D j (z.2 j))

/-- The matrix and state entries along a transverse line, with the
base point at parameter zero. -/
structure Curve (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : ℝ → E →L[ℝ] E
  D : ι → ℝ → E →L[ℝ] E
  V : ℝ → E
  W : ι → ℝ → E

def Curve.speed (b : Curve ι E) (c : Coeff ι E) (r : ℝ) : ℝ :=
  -c.ℓ (b.M r (b.V r) + ∑ j, b.D j r (b.W j r))

/-- Coefficient chain rules using M_{K_j} = -C_j and ∂ᵢU = Wᵢ.
There is no assumption on the three parts of the derivative of σ. -/
structure Trace (b : Curve ι E) (c : Coeff ι E) (q : Model ι E)
    (x : Jet ι E) (i : ι) : Prop where
  M : b.M 0 = c.M
  D : ∀ j, b.D j 0 = c.D j
  V : b.V 0 = c.V
  W : ∀ j, b.W j 0 = q.W j
  dM : HasDerivAt b.M (q.MU (q.W i) - ∑ j, (x.g i).2 j • c.C j) 0
  dD : ∀ j, HasDerivAt (b.D j) (q.DU j (q.W i)) 0
  dV : HasDerivAt b.V (x.y i).1 0
  dW : ∀ j, HasDerivAt (b.W j) ((x.y i).2 j) 0
  speed : deriv (b.speed c) 0 = x.σy i

variable {c : Coeff ι E} {q : Model ι E} {x : Jet ι E}

theorem Trace.split {b : Curve ι E} {i : ι} (hb : Trace b c q x i) :
    x.σy i = sigmaU c q (q.W i) + sigmaK c (x.g i).2 + sigmaH c (x.y i) := by
  have hm := hb.dM.clm_apply hb.dV
  rw [hb.M, hb.V] at hm
  have hd (j : ι) := (hb.dD j).clm_apply (hb.dW j)
  have hd' (j : ι) : HasDerivAt (fun r => b.D j r (b.W j r))
      (q.DU j (q.W i) (q.W j) + c.D j ((x.y i).2 j)) 0 := by
    simpa only [hb.D, hb.W] using hd j
  have hg := hm.add (HasDerivAt.sum (u := Finset.univ)
    (A := fun j r => b.D j r (b.W j r))
    (A' := fun j => q.DU j (q.W i) (q.W j) + c.D j ((x.y i).2 j)) fun j _ => hd' j)
  have hs := (c.ℓ.hasFDerivAt.comp_hasDerivAt 0 hg).neg
  rw [← hb.speed]
  refine hs.deriv.trans ?_
  simp only [sigmaU, sigmaK, sigmaH, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    Finset.sum_add_distrib, map_add, map_sub]
  abel

/-- The unprojected V equation and the compatibility equation W_a from
Section 4. The derivatives of V obey the fixed label constraint. -/
structure Raw (c : Coeff ι E) (q : Model ι E) (x : Jet ι E) : Prop where
  Ri : ∀ i, c.ℓ (c.Ri i) = 0
  time : c.ℓ x.t.1 = 0
  label : c.ℓ x.a.1 = 0
  v : c.J • (x.t.1 + c.σ • x.a.1) + c.M x.a.1 +
      c.J • (∑ i, c.D i (x.y i).1) + (∑ i, c.C i (slope c (x.g i).2)) +
      x.σa • c.R - c.J • (∑ i, x.σy i • c.Ri i) = sourceV c q
  compat : ∀ i, x.a.2 i = c.J • (x.y i).1 + slope c (x.g i).2 +
      (x.g i).1 • c.V + q.RU (q.W i)

/-- Equation (recover). The term containing σ_a vanishes under P. -/
theorem recover (hR : c.ℓ c.R = 1) (h : Raw c q x) :
    c.P (c.M x.a.1) + (c.J * c.σ) • x.a.1 =
      -(c.J • x.t.1) - c.J • (∑ i, c.P (c.D i (x.y i).1)) -
      (∑ i, c.P (c.C i (slope c (x.g i).2))) +
      c.J • (∑ i, x.σy i • c.Ri i) + c.P (sourceV c q) := by
  have hr : c.P c.R = 0 := Inverse.project_polarization (ℓ := c.ℓ.toLinearMap) hR
  have hi (i : ι) := c.P_fixed _ (h.Ri i)
  have hp := congrArg c.P h.v
  simp only [map_add, map_sub, map_smul, map_sum, hr, hi, smul_zero,
    c.P_fixed _ h.time, c.P_fixed _ h.label, smul_add, smul_smul] at hp
  rw [← hp]
  abel

/-- The array of tangential derivatives consists of the time derivative
and one state derivative for each transverse direction. -/
abbrev Tangent (ι E : Type*) := State ι E × (ι → State ι E)

/-- Collect the state derivatives before applying the inverse. -/
def statePart (c : Coeff ι E) (z : Tangent ι E) : E :=
  -z.1.1 - (∑ i, c.P (c.D i (z.2 i).1)) + ∑ i, sigmaH c (z.2 i) • c.Ri i

def geometryPart (c : Coeff ι E) (g : ι → Geometry ι) : E :=
  -(∑ i, c.P (c.C i (slope c (g i).2))) +
    c.J • (∑ i, sigmaK c (g i).2 • c.Ri i)

def sourcePart (c : Coeff ι E) (q : Model ι E) : E :=
  c.J • (∑ i, sigmaU c q (q.W i) • c.Ri i) + c.P (sourceV c q)

/-- E acts linearly on the full tangential array. Its W rows extract
the transverse derivatives of V without applying the inverse. -/
def stateMap (c : Coeff ι E) (L : E →ₗ[ℝ] E) : Tangent ι E →ₗ[ℝ] State ι E where
  toFun z := (L (statePart c z), fun i => (z.2 i).1)
  map_add' z w := by
    apply Prod.ext
    · change L (statePart c (z + w)) = L (statePart c z) + L (statePart c w)
      rw [← map_add]
      apply congrArg L
      have hadd (v w : State ι E) : sigmaH c (v + w) = sigmaH c v + sigmaH c w := by
        simp only [sigmaH, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
          Finset.sum_add_distrib]
        abel
      simp only [statePart, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
        Finset.sum_add_distrib, hadd, add_smul]
      abel
    · rfl
  map_smul' r z := by
    apply Prod.ext
    · change L (statePart c (r • z)) = r • L (statePart c z)
      rw [← map_smul]
      apply congrArg L
      have hmul (v : State ι E) : sigmaH c (r • v) = r * sigmaH c v := by
        simp only [sigmaH, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
          ← Finset.smul_sum, ← smul_add, smul_eq_mul, mul_neg]
      simp only [statePart, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        map_smul, smul_sub, smul_add, smul_neg, ← Finset.smul_sum, hmul, mul_smul]
    · rfl

/-- B acts on derivatives of (ΔJ,K) only. -/
def geometryMap (c : Coeff ι E) (L : E →ₗ[ℝ] E) : (ι → Geometry ι) →ₗ[ℝ] State ι E where
  toFun g := (L (geometryPart c g), fun i => slope c (g i).2 + (g i).1 • c.V)
  map_add' g k := by
    apply Prod.ext
    · change L (geometryPart c (g + k)) = L (geometryPart c g) + L (geometryPart c k)
      rw [← map_add]
      apply congrArg L
      simp only [geometryPart, slope, sigmaK, Prod.snd_add, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, map_add, smul_add]
      abel
    · funext i
      simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, slope, add_smul,
        Finset.sum_add_distrib]
      abel
  map_smul' r g := by
    apply Prod.ext
    · change L (geometryPart c (r • g)) = r • L (geometryPart c g)
      rw [← map_smul]
      apply congrArg L
      simp only [geometryPart, slope, sigmaK, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        mul_smul, ← Finset.smul_sum, map_smul, smul_add, smul_neg, smul_comm c.J r]
    · funext i
      simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, slope, smul_eq_mul,
        mul_smul, ← Finset.smul_sum, smul_add, RingHom.id_apply]

def source (c : Coeff ι E) (q : Model ι E) (L : E →ₗ[ℝ] E) : State ι E :=
  (L (sourcePart c q), fun i => q.RU (q.W i))

theorem source_zero (L : E →ₗ[ℝ] E) (hV : c.V = 0) (hW : ∀ i, q.W i = 0) :
    source c q L = 0 := by
  simp [source, sourcePart, sourceV, sigmaU, hV, hW]
  rfl

variable [FiniteDimensional ℝ E]

/-- Substitute the actual derivative of σ and invert only the first row.
No derivative is taken of the inverse here. -/
theorem normal (h : Gap c) (hr : Raw c q x)
    (b : ι → Curve ι E) (hb : ∀ i, Trace (b i) c q x i) :
    x.a = c.J • stateMap c h.solve (x.t, x.y) +
      geometryMap c h.solve x.g + source c q h.solve := by
  have hp := recover h.unit hr
  simp only [fun i => (hb i).split, add_smul, Finset.sum_add_distrib, smul_add] at hp
  have he : c.P (c.M x.a.1) + (c.J * c.σ) • x.a.1 =
      c.J • statePart c (x.t, x.y) + geometryPart c x.g + sourcePart c q := by
    rw [hp]
    simp only [statePart, geometryPart, sourcePart, smul_add, smul_sub, smul_neg]
    abel
  apply Prod.ext
  · change x.a.1 = c.J • h.solve (statePart c (x.t, x.y)) +
      h.solve (geometryPart c x.g) + h.solve (sourcePart c q)
    rw [← map_smul, ← map_add, ← map_add, ← he, h.solve_left _ hr.label]
  · funext i
    change x.a.2 i = c.J • (x.y i).1 +
      (slope c (x.g i).2 + (x.g i).1 • c.V) + q.RU (q.W i)
    rw [hr.compat, add_assoc (c.J • _)]

section Directions

variable [DecidableEq ι]

/-- Restrict a linear operator on a finite array to one component. -/
def direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : (ι → F) →ₗ[ℝ] State ι E) (i : ι) : F →L[ℝ] State ι E :=
  LinearMap.toContinuousLinearMap (A.comp (LinearMap.single ℝ (fun _ : ι => F) i))

omit [FiniteDimensional ℝ E] in
theorem decompose {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : (ι → F) →ₗ[ℝ] State ι E) (u : ι → F) :
    A u = ∑ i, direction A i (u i) := by
  change A u = ∑ i, A (Pi.single i (u i))
  rw [← map_sum, Finset.univ_sum_single]

def timeMap (h : Gap c) : State ι E →L[ℝ] State ι E :=
  LinearMap.toContinuousLinearMap ((stateMap c h.solve).comp
    (LinearMap.inl ℝ (State ι E) (ι → State ι E)))

def transverseMap (h : Gap c) (i : ι) : State ι E →L[ℝ] State ι E :=
  direction ((stateMap c h.solve).comp
    (LinearMap.inr ℝ (State ι E) (ι → State ι E))) i

def slopeMap (h : Gap c) (i : ι) : Geometry ι →L[ℝ] State ι E :=
  direction (geometryMap c h.solve) i

/-- Equation (normal) with one continuous linear map per direction. -/
theorem normal_directions (h : Gap c) (hr : Raw c q x)
    (b : ι → Curve ι E) (hb : ∀ i, Trace (b i) c q x i) :
    x.a = c.J • (timeMap h x.t + ∑ i, transverseMap h i (x.y i)) +
      (∑ i, slopeMap h i (x.g i)) + source c q h.solve := by
  have he : stateMap c h.solve (x.t, x.y) = timeMap h x.t +
      ∑ i, transverseMap h i (x.y i) := by
    unfold transverseMap
    rw [← decompose]
    change stateMap c h.solve (x.t, x.y) =
      stateMap c h.solve (x.t, 0) + stateMap c h.solve (0, x.y)
    rw [← map_add]
    simp
  unfold slopeMap
  rw [normal h hr b hb, he, decompose (geometryMap c h.solve)]

/-- The coefficient cost of each derivative is explicit. Only state terms
come with the extra small factor |J|. -/
theorem normal_bound (h : Gap c) (hr : Raw c q x)
    (b : ι → Curve ι E) (hb : ∀ i, Trace (b i) c q x i) :
    ‖x.a‖ ≤ |c.J| * (‖timeMap h‖ * ‖x.t‖ + ∑ i, ‖transverseMap h i‖ * ‖x.y i‖) +
      (∑ i, ‖slopeMap h i‖ * ‖x.g i‖) + ‖source c q h.solve‖ := by
  rw [normal_directions h hr b hb]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ((timeMap h).le_opNorm _) ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (transverseMap h i).le_opNorm _)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (slopeMap h i).le_opNorm _)

end Directions

end

end Cusp.Normal
