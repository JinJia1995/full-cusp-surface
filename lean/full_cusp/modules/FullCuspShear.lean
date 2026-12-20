import BranchSolve
import CartesianSystem
import CylinderData
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# An autonomous system for a change of time

The new state is a pair (u,z). Two linear measurements d(z), s(z) of
the passive variable z prescribe the time scale and its transverse slope.
For t = (1+d)τ the slope needed in the new time matrix is s = τ∇d.
The hyperbolicity region is determined by the original state domain,
a positive time scale and positivity of the new time form.
-/

namespace Cusp.FullShear.Aug
open Set Filter Branch
open scoped ContDiff Topology InnerProductSpace
noncomputable section

abbrev State (E W : Type) := WithLp 2 (E × W)

variable {n : ℕ} {E W : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

section Coordinates

def coords : State E W ≃L[ℝ] E × W := WithLp.prodContinuousLinearEquiv 2 ℝ E W

def physical : State E W →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E W).comp coords.toContinuousLinearMap

def passive : State E W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ E W).comp coords.toContinuousLinearMap

def pair (u : E) (z : W) : State E W := coords.symm (u,z)

def lift : E →L[ℝ] State E W :=
  coords.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E W)

def extra : W →L[ℝ] State E W :=
  coords.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E W)

@[simp] theorem physical_pair (u : E) (z : W) : physical (pair u z) = u := rfl
@[simp] theorem passive_pair (u : E) (z : W) : passive (pair u z) = z := rfl
@[simp] theorem physical_lift (u : E) : physical (lift (W := W) u) = u := rfl
@[simp] theorem passive_lift (u : E) : passive (lift (W := W) u) = 0 := rfl
@[simp] theorem physical_extra (z : W) : physical (extra (E := E) z) = 0 := rfl
@[simp] theorem passive_extra (z : W) : passive (extra (E := E) z) = z := rfl

@[ext] theorem state_ext {p q : State E W} (hu : physical p = physical q)
    (hz : passive p = passive q) : p = q :=
  coords.injective (Prod.ext hu hz)

theorem pair_add (u : E) (z : W) : pair u z = lift u + extra z := by
  apply state_ext <;> simp

theorem state_zero_iff (p : State E W) : p = 0 ↔ physical p = 0 ∧ passive p = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hu,hz⟩
    apply state_ext <;> simp [hu,hz]

end Coordinates

/-- The coefficient multiplying the new time derivative, before inversion. -/
def timeMatrix (D : Fin n → E → E →L[ℝ] E) (u : E) (k : Fin n → ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ∑ i, k i • D i u

theorem timeMatrix_apply (u v : E) (k : Fin n → ℝ) :
    timeMatrix D u k v = v - ∑ i, k i • D i u v := by
  simp [timeMatrix, ContinuousLinearMap.sum_apply]

@[simp] theorem timeMatrix_zero (u : E) :
    timeMatrix D u 0 = ContinuousLinearMap.id ℝ E := by simp [timeMatrix]

def clock (D : Fin n → E → E →L[ℝ] E) (s : W →L[ℝ] (Fin n → ℝ))
    (p : State E W) : E →L[ℝ] E := timeMatrix D (physical p) (s (passive p))

def scale (d : W →L[ℝ] ℝ) (p : State E W) : ℝ := 1 + d (passive p)

/-- Positivity is imposed only on the physical block. The passive metric is fixed. -/
def domain (D : Fin n → E → E →L[ℝ] E) (B : E → LocalEnergy.Form E) (Ω : Set E)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) : Set (State E W) :=
  {p | physical p ∈ Ω ∧ 0 < scale d p ∧ ∀ v, v ≠ 0 → 0 < B (physical p) (clock D s p v) v}

/-- New symmetrizer on the full state space. -/
def metric (D : Fin n → E → E →L[ℝ] E) (B : E → LocalEnergy.Form E)
    (s : W →L[ℝ] (Fin n → ℝ)) (p : State E W) : LocalEnergy.Form (State E W) :=
  ((B (physical p)).comp (clock D s p)).bilinearComp physical physical +
    (innerSL ℝ : LocalEnergy.Form W).bilinearComp passive passive

theorem metric_apply (s : W →L[ℝ] (Fin n → ℝ)) (p v r : State E W) :
    metric D B s p v r =
    B (physical p) (clock D s p (physical v)) (physical r) + ⟪passive v, passive r⟫_ℝ :=
  rfl

/-- The same transformation acts on each physical spatial matrix C.
The passive block P is constant. -/
def block (C : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (P : W →L[ℝ] W)
    (p : State E W) : State E W →L[ℝ] State E W :=
  lift.comp ((scale d p • (clock D s p).inverse.comp (C (physical p))).comp physical) +
    extra.comp (P.comp passive)

def longitudinal (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (P : W →L[ℝ] W) :=
  block A D d s P

def transverse (D : Fin n → E → E →L[ℝ] E)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (i : Fin n) :=
  block (D i) D d s 0

variable {C : E → E →L[ℝ] E} {d : W →L[ℝ] ℝ}
  {s : W →L[ℝ] (Fin n → ℝ)} {P : W →L[ℝ] W} {p : State E W}

@[simp] theorem physical_block (v : State E W) :
    physical (block C D d s P p v) =
      scale d p • (clock D s p).inverse (C (physical p) (physical v)) := by
  simp [block]

@[simp] theorem passive_block (v : State E W) :
    passive (block C D d s P p v) = P (passive v) := by
  simp [block]

@[simp] theorem scale_lift (u : E) : scale d (lift u) = 1 := by simp [scale]
@[simp] theorem clock_lift (u : E) : clock D s (lift u) = ContinuousLinearMap.id ℝ E := by
  simp [clock]

@[simp] theorem block_lift (u v : E) :
    block C D d s P (lift u) (lift v) = lift (C u v) := by
  apply state_ext <;> simp

theorem lift_mem (sys : Symmetric A D B Ω) (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ))
    {u : E} (hu : u ∈ Ω) : lift u ∈ domain D B Ω d s := by
  exact ⟨hu, by simp, fun v hv => by simpa only [physical_lift, clock_lift,
    ContinuousLinearMap.id_apply] using sys.positive u hu v hv⟩

/-- Lifting the plane wave leaves the speed and its derivatives unchanged. -/
theorem deriv_lift (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (lift (W := W) ∘ f) x = lift (deriv f x) :=
  ((lift (W := W)).hasFDerivAt.comp_hasDerivAt x
    (hf.differentiable (by simp) x).hasDerivAt).deriv

/-- Simplicity uses only the absence of the single speed w(x₀)
from the passive spectrum. No simplicity of P is needed. -/
theorem profile (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (P : W →L[ℝ] W)
    (sep : ∀ z, P z = w x₀ • z → z = 0) :
    Profile (longitudinal A D d s P) (lift ∘ f) w x₀ (domain D B Ω d s) := by
  refine ⟨(lift (E := E) (W := W)).contDiff.comp prof.smooth, prof.speed, ?_, prof.negative,
    prof.strict, prof.cubic, ?_, ?_, prof.tail, ?_, ?_⟩
  · intro x
    simp only [deriv_lift prof.smooth, Function.comp_apply, longitudinal,
      block_lift, prof.wave, map_smul]
  · rw [deriv_lift prof.smooth]
    intro h
    exact prof.tangent (by simpa only [physical_lift, map_zero] using congrArg physical h)
  · intro v hv
    have hz := sep (passive v) (by
      simpa only [longitudinal, passive_block, map_smul] using congrArg passive hv)
    have hu : A (f x₀) (physical v) = w x₀ • physical v := by
      simpa [longitudinal] using congrArg physical hv
    obtain ⟨a,ha⟩ := prof.simple _ hu
    refine ⟨a,?_⟩
    rw [deriv_lift prof.smooth]
    apply state_ext <;> simp [hz,ha]
  · obtain ⟨r,hr⟩ := prof.stationary
    exact ⟨r,fun x y h => congrArg lift (hr x y h)⟩
  · intro x a ha
    simpa only [Function.comp_apply, map_add, map_smul, map_sub] using
      lift_mem sys d s (prof.inside x a ha)

theorem scale_smooth (d : W →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (scale (E := E) d) :=
  contDiff_const.add (d.comp (passive (E := E))).contDiff

theorem clock_smooth (sys : Symmetric A D B Ω)
    (s : W →L[ℝ] (Fin n → ℝ)) (hu : physical p ∈ Ω) :
    ContDiffAt ℝ ∞ (clock D s) p := by
  have h : ContDiffAt ℝ ∞ (fun q : State E W => s (passive q)) p :=
    (s.comp (passive (E := E))).contDiff.contDiffAt
  exact contDiffAt_const.sub (ContDiffAt.sum fun i _ =>
    (contDiffAt_pi.mp h i).smul
      ((sys.transverse i _ hu).comp p (physical (E := E) (W := W)).contDiff.contDiffAt))

theorem form_smooth (sys : Symmetric A D B Ω)
    (s : W →L[ℝ] (Fin n → ℝ)) (hu : physical p ∈ Ω) :
    ContDiffAt ℝ 1 (fun q : State E W => (B (physical q)).comp (clock D s q)) p :=
  ((sys.metric _ hu).comp p (physical (E := E) (W := W)).contDiff.contDiffAt).clm_comp
    ((clock_smooth sys s hu).of_le (by simp))

theorem metric_smooth (sys : Symmetric A D B Ω)
    (s : W →L[ℝ] (Fin n → ℝ)) (hu : physical p ∈ Ω) :
    ContDiffAt ℝ 1 (metric D B s) p := by
  let R := (ContinuousLinearMap.compL ℝ (State E W) E ℝ).flip physical
  have h := (form_smooth sys s hu).clm_comp (contDiffAt_const (c := physical (W := W)))
  exact ((contDiffAt_const (c := R)).clm_comp h).add contDiffAt_const

/-- Strict positivity on all nonzero vectors is open. Compactness
is used on the unit sphere before extending by homogeneity. -/
theorem positive_near {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ E]
    {H : X → LocalEnergy.Form E} {x : X} (hc : ContDiffAt ℝ 1 H x)
    (hp : ∀ v, v ≠ 0 → 0 < H x v v) :
    ∀ᶠ y in 𝓝 x, ∀ v, v ≠ 0 → 0 < H y v v := by
  have h : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < H y v v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := fun y v => 0 < H y v v)
    intro v hv
    have hv₀ : v ≠ 0 := by
      intro he
      simp [he] at hv
    have reg : ContDiffAt ℝ 1 (fun q : X × E => H q.1 q.2 q.2) (x,v) :=
      ((hc.comp (x,v) contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
    exact reg.continuousAt.eventually (eventually_gt_nhds (hp v hv₀))
  filter_upwards [h] with y hy
  intro v hv
  have hn := norm_pos_iff.mpr hv
  have unit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have pos := hy _ unit
  rw [map_smul (H y), ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at pos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right pos (inv_nonneg.mpr hn.le))
    (inv_nonneg.mpr hn.le)

theorem domain_open [FiniteDimensional ℝ E] (sys : Symmetric A D B Ω)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) : IsOpen (domain D B Ω d s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hu := ((physical (E := E) (W := W)).continuous.tendsto p).eventually
    (sys.domain.mem_nhds hp.1)
  have ht := ((scale_smooth d).continuous.tendsto p).eventually (eventually_gt_nhds hp.2.1)
  have hB := positive_near (form_smooth sys s hp.1) hp.2.2
  exact hu.and (ht.and hB)

theorem clock_injective (hp : p ∈ domain D B Ω d s) : Function.Injective (clock D s p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra h
  have pos := hp.2.2 v h
  simp [hv] at pos

theorem clock_invertible [FiniteDimensional ℝ E] (hp : p ∈ domain D B Ω d s) :
    (clock D s p).IsInvertible :=
  derivative_equiv _ (clock_injective hp)

theorem clock_block [FiniteDimensional ℝ E] (hp : p ∈ domain D B Ω d s)
    (C : E → E →L[ℝ] E) (P : W →L[ℝ] W) (v : State E W) :
    clock D s p (physical (block C D d s P p v)) =
      scale d p • C (physical p) (physical v) := by
  rw [physical_block, map_smul]
  exact congrArg (fun z => scale d p • z)
    ((clock_invertible hp).inverse_apply_eq.mp rfl).symm

/-- The slope may point in any transverse direction. Self-adjointness
of each Dᵢ with respect to B makes the time form symmetric. -/
theorem clock_adjoint (sys : Symmetric A D B Ω)
    (s : W →L[ℝ] (Fin n → ℝ)) (hu : physical p ∈ Ω) (v r : E) :
    B (physical p) (clock D s p v) r = B (physical p) v (clock D s p r) := by
  simp only [clock, timeMatrix_apply, map_sub, map_sum, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp only [fun i => sys.adjD i _ hu]

theorem metric_symmetry (sys : Symmetric A D B Ω)
    (s : W →L[ℝ] (Fin n → ℝ)) (hu : physical p ∈ Ω) (v r : State E W) :
    metric D B s p v r = metric D B s p r v := by
  rw [metric_apply, metric_apply, clock_adjoint sys s hu,
    sys.symmetry _ hu, real_inner_comm (passive v)]

theorem metric_positive (hp : p ∈ domain D B Ω d s)
    (v : State E W) (hv : v ≠ 0) : 0 < metric D B s p v v := by
  rw [metric_apply]
  by_cases h : physical v = 0
  · have hz : passive v ≠ 0 := fun hz => hv ((state_zero_iff v).mpr ⟨h,hz⟩)
    simpa [h] using real_inner_self_pos.mpr hz
  exact add_pos_of_pos_of_nonneg (hp.2.2 _ h) real_inner_self_nonneg

theorem block_adjoint [FiniteDimensional ℝ E] (sys : Symmetric A D B Ω)
    (hp : p ∈ domain D B Ω d s)
    (hC : ∀ v r, B (physical p) (C (physical p) v) r =
      B (physical p) v (C (physical p) r))
    (hP : ∀ z r, ⟪P z, r⟫_ℝ = ⟪z, P r⟫_ℝ) (v r : State E W) :
    metric D B s p (block C D d s P p v) r = metric D B s p v (block C D d s P p r) := by
  rw [metric_apply, metric_apply, clock_block hp, clock_adjoint sys s hp.1,
    clock_block hp, passive_block, passive_block, hP, map_smul (B (physical p)),
    ContinuousLinearMap.smul_apply, map_smul, hC]

theorem block_smooth [FiniteDimensional ℝ E] (sys : Symmetric A D B Ω)
    (hp : p ∈ domain D B Ω d s) (hC : ContDiffAt ℝ ∞ C (physical p)) (P : W →L[ℝ] W) :
    ContDiffAt ℝ ∞ (block C D d s P) p := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : ContDiffAt ℝ ∞ (fun q => (clock D s q).inverse) p :=
    (clock_invertible hp).contDiffAt_map_inverse.comp p (clock_smooth sys s hp.1)
  have h := (scale_smooth d).contDiffAt.smul (hi.clm_comp
    (hC.comp p (physical (E := E) (W := W)).contDiff.contDiffAt))
  exact ((contDiffAt_const (c := lift (E := E) (W := W))).clm_comp
    (h.clm_comp (contDiffAt_const (c := physical (E := E) (W := W))))).add contDiffAt_const

/-- A symmetric passive longitudinal block gives a symmetric augmented system.
No cone assumption or spectral separation enters this part of the proof. -/
theorem symmetric [FiniteDimensional ℝ E] (sys : Symmetric A D B Ω)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (P : W →L[ℝ] W)
    (hP : ∀ z v, ⟪P z, v⟫_ℝ = ⟪z, P v⟫_ℝ) :
    Symmetric (longitudinal A D d s P) (transverse D d s)
      (metric D B s) (domain D B Ω d s) where
  domain := domain_open sys d s
  metric _ hp := metric_smooth sys s hp.1
  positive _ hp := metric_positive hp
  symmetry _ hp := metric_symmetry sys s hp.1
  longitudinal _ hp := block_smooth sys hp (sys.longitudinal _ hp.1) P
  transverse i _ hp := block_smooth sys hp (sys.transverse i _ hp.1) 0
  adjA _ hp := block_adjoint (C := A) sys hp (sys.adjA _ hp.1) hP
  adjD i _ hp := block_adjoint (C := D i) (P := 0) sys hp (sys.adjD i _ hp.1)
    (by simp)

/-! ## The two rows of the Cartesian equation -/

theorem row_iff [FiniteDimensional ℝ E] (hp : p ∈ domain D B Ω d s)
    (A : E → E →L[ℝ] E) (P : W →L[ℝ] W) (t x : State E W) (y : Fin n → State E W) :
    t + longitudinal A D d s P p x + ∑ i, transverse D d s i p (y i) = 0 ↔
    clock D s p (physical t) +
      scale d p • (A (physical p) (physical x) + ∑ i, D i (physical p) (physical (y i))) = 0 ∧
      passive t + P (passive x) = 0 := by
  rw [state_zero_iff]
  have test (v : E) : v = 0 ↔ clock D s p v = 0 :=
    ⟨fun h => by rw [h,map_zero],fun h => clock_injective hp (h.trans (map_zero _).symm)⟩
  rw [test]
  simp only [longitudinal, transverse, map_sum, map_add, clock_block hp, passive_block,
    ContinuousLinearMap.zero_apply, Finset.sum_const_zero, add_zero, smul_add,
    Finset.smul_sum, add_assoc]

section Cartesian

open Cusp.Cartesian

def physicalResidual (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (c : ℝ) (k : Fin n → ℝ) (U : Space n → E) (x : Space n) : E :=
  (fderiv ℝ U x (e none) - ∑ i, k i • D i (U x) (fderiv ℝ U x (e none))) +
    c • (A (U x) (fderiv ℝ U x (e (some 0))) +
      ∑ i, D i (U x) (fderiv ℝ U x (e (some i.succ))))

def transport (P : W →L[ℝ] W) (Z : Space n → W) (x : Space n) : Prop :=
  fderiv ℝ Z x (e none) + P (fderiv ℝ Z x (e (some 0))) = 0

variable {x : Space n}

/-- Splitting the augmented PDE is exact, including all the terms
in the new time coefficient. -/
theorem equation_iff [FiniteDimensional ℝ E] {F : Space n → State E W}
    (hF : DifferentiableAt ℝ F x) (hp : F x ∈ domain D B Ω d s) :
    equation (longitudinal A D d s P) (transverse D d s) F x ↔
      physicalResidual A D (scale d (F x)) (s (passive (F x))) (physical ∘ F) x = 0 ∧
      transport P (passive ∘ F) x := by
  have hU := ((physical (E := E) (W := W)).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have hZ := ((passive (E := E) (W := W)).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  rw [equation, row_iff hp, clock, timeMatrix_apply, physicalResidual, transport, hU, hZ]
  rfl

theorem equation_pair_iff [FiniteDimensional ℝ E] {U : Space n → E} {Z : Space n → W}
    (hU : DifferentiableAt ℝ U x) (hZ : DifferentiableAt ℝ Z x)
    (hp : pair (U x) (Z x) ∈ domain D B Ω d s) :
    equation (longitudinal A D d s P) (transverse D d s) (fun y => pair (U y) (Z y)) x ↔
      physicalResidual A D (1 + d (Z x)) (s (Z x)) U x = 0 ∧ transport P Z x :=
  equation_iff (F := fun y => pair (U y) (Z y))
    ((coords (E := E) (W := W)).symm.differentiableAt.comp x (hU.prodMk hZ)) hp

end Cartesian

/-! ## Pairing the initial perturbations

Each derivative is taken in the distributional sense on the cover. The
square of the norm on one cell is exactly additive for the two blocks.
-/
section Data
open Cusp.Cartesian Strip MeasureTheory

abbrev Jets (n : ℕ) (E : Type) := List (Fin (n+1)) → Point n → E

def pairJets (J : Jets n E) (K : Jets n W) : Jets n (State E W) :=
  fun α x => pair (J α x) (K α x)

def mass (N : ℕ) (period : Fin n → ℝ) (center radius : ℝ) (J : Jets n E) : ℝ :=
  ∑ α ∈ StripNorm.words (Fin (n+1)) (N+1),
    ∫ x in supportCell period center radius, ‖J α x‖^2

def size (N : ℕ) (period : Fin n → ℝ) (center radius : ℝ) (J : Jets n E) : ℝ :=
  Real.sqrt (mass N period center radius J)

variable {N : ℕ} {period : Fin n → ℝ} {center radius : ℝ}
  {J : Jets n E} {K : Jets n W}

theorem pair_square (hJ : WeakPerturbation N period center radius J)
    (hK : WeakPerturbation N period center radius K)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) (S : Set (Point n)) (hS : IsCompact S) :
    MemLp (pairJets J K α) 2 (volume.restrict S) := by
  have u := (lift (E := E) (W := W)).comp_memLp' (hJ.square α hα S hS)
  have v := (extra (E := E) (W := W)).comp_memLp' (hK.square α hα S hS)
  unfold pairJets
  simpa only [pair_add, Pi.add_def, Function.comp_def] using u.add v

theorem weak_pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (hJ : WeakPerturbation N period center radius J)
    (hK : WeakPerturbation N period center radius K) :
    WeakPerturbation N period center radius (pairJets J K) := by
  refine ⟨pair_square hJ hK, ?_, ?_, ?_⟩
  · letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    letI : CompleteSpace W := FiniteDimensional.complete ℝ W
    letI : CompleteSpace (State E W) := FiniteDimensional.complete ℝ (State E W)
    intro α hα j ψ hψ hc
    have loc (β : List (Fin (n+1))) (hβ : β.length ≤ N+1) :=
      (local_square_integrable _ (pair_square hJ hK β hβ)).1
    have h₁ := (loc (α ++ [j]) (by simpa using hα)).integrable_smul_left_of_hasCompactSupport
      hψ.continuous hc
    have h₂ := (loc α (by omega)).integrable_smul_left_of_hasCompactSupport
      ((hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Pi.single j 1)))
      (hc.fderiv_apply ℝ _)
    rw [state_zero_iff, map_add, map_add, ← physical.integral_comp_comm h₁,
      ← physical.integral_comp_comm h₂, ← passive.integral_comp_comm h₁,
      ← passive.integral_comp_comm h₂]
    simp only [map_smul, pairJets, physical_pair, passive_pair]
    exact ⟨hJ.derivative α hα j ψ hψ hc, hK.derivative α hα j ψ hψ hc⟩
  · intro j
    filter_upwards [hJ.periodic j,hK.periodic j] with x hj hk
    simp only [pairJets,hj,hk]
  · filter_upwards [hJ.outside,hK.outside] with x hj hk
    intro hx
    rw [state_zero_iff]
    exact ⟨hj hx,hk hx⟩

omit [InnerProductSpace ℝ E] in
theorem mass_nonneg : 0 ≤ mass N period center radius J :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

omit [InnerProductSpace ℝ E] in
theorem size_sq : size N period center radius J ^ 2 = mass N period center radius J :=
  Real.sq_sqrt mass_nonneg

theorem norm_pair_sq (u : E) (v : W) :
    ‖pair u v‖^2 = ‖u‖^2 + ‖v‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (pair u v)

theorem mass_pair (hJ : WeakPerturbation N period center radius J)
    (hK : WeakPerturbation N period center radius K) :
    mass N period center radius (pairJets J K) =
      mass N period center radius J + mass N period center radius K := by
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hc : IsCompact (supportCell period center radius) := isCompact_Icc
  have len := StripNorm.mem_words.mp hα
  have h₁ := (local_square_integrable _ (hJ.square α len)).2.integrableOn_isCompact hc
  have h₂ := (local_square_integrable _ (hK.square α len)).2.integrableOn_isCompact hc
  simp only [pairJets, norm_pair_sq]
  exact integral_add h₁ h₂

theorem size_pair_sq (hJ : WeakPerturbation N period center radius J)
    (hK : WeakPerturbation N period center radius K) :
    size N period center radius (pairJets J K) ^ 2 =
      size N period center radius J ^ 2 + size N period center radius K ^ 2 := by
  rw [size_sq,size_sq,size_sq,mass_pair hJ hK]

theorem size_pair_le (hJ : WeakPerturbation N period center radius J)
    (hK : WeakPerturbation N period center radius K) :
    size N period center radius (pairJets J K) ≤
      size N period center radius J + size N period center radius K := by
  have hu : 0 ≤ size N period center radius J := Real.sqrt_nonneg _
  have hv : 0 ≤ size N period center radius K := Real.sqrt_nonneg _
  nlinarith only [size_pair_sq hJ hK,hu,hv,mul_nonneg hu hv]

/-- The auxiliary cutoff may use a wider interval than the input h. -/
theorem enlarge {a b : ℝ} (h : WeakPerturbation N period center radius J)
    (left : a-b ≤ center-radius) (right : center+radius ≤ a+b) :
    WeakPerturbation N period a b J := by
  refine ⟨h.square,h.derivative,h.periodic,?_⟩
  filter_upwards [h.outside] with x hx
  intro far
  apply hx
  by_contra! near
  obtain ⟨lo,hi⟩ := abs_lt.mp near
  exact (not_lt_of_ge far) (abs_lt.mpr ⟨by linarith only [left,lo],
    by linarith only [right,hi]⟩)

theorem size_invariant [FiniteDimensional ℝ E] {a b : ℝ}
    (h : WeakPerturbation N period center radius J) (h' : WeakPerturbation N period a b J) :
    size N period center radius J = size N period a b J := by
  let l := min (center-radius) (a-b) - 1
  let r := max (center+radius) (a+b) + 1
  have hl : l < min (center-radius) (a-b) := sub_lt_self _ zero_lt_one
  have hr : max (center+radius) (a+b) < r := lt_add_one _
  unfold size mass
  congr 1
  exact Finset.sum_congr rfl fun α hα =>
    (h.support_integral α (StripNorm.mem_words.mp hα) l r (hl.trans_le (min_le_left _ _))
      ((le_max_left _ _).trans_lt hr)).symm.trans
    (h'.support_integral α (StripNorm.mem_words.mp hα) l r (hl.trans_le (min_le_right _ _))
      ((le_max_right _ _).trans_lt hr))

theorem small_pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] {a b η : ℝ}
    (hJ : WeakPerturbation N period center radius J)
    (hK : WeakPerturbation N period a b K)
    (left : a-b ≤ center-radius) (right : center+radius ≤ a+b)
    (bound : size N period center radius J + size N period a b K ≤ η) :
    WeakPerturbation N period a b (pairJets J K) ∧ size N period a b (pairJets J K) ≤ η := by
  have h := enlarge hJ left right
  rw [size_invariant hJ h] at bound
  exact ⟨weak_pair h hK,(size_pair_le h hK).trans bound⟩

end Data

end
end Cusp.FullShear.Aug
#print axioms Cusp.FullShear.Aug.profile
#print axioms Cusp.FullShear.Aug.symmetric
#print axioms Cusp.FullShear.Aug.equation_iff
#print axioms Cusp.FullShear.Aug.equation_pair_iff
#print axioms Cusp.FullShear.Aug.weak_pair
#print axioms Cusp.FullShear.Aug.size_pair_sq
#print axioms Cusp.FullShear.Aug.small_pair
