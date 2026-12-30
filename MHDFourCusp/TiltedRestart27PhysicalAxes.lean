import MHDFourCusp.TiltedRestart27ClockAxes
import MHDFourCusp.TiltedRestart27Disk
import MHDFourCusp.PressureCoordinateColumns

/-!
# Deriving all four Cartesian columns in the limiting chart

The angle-dependent translation must be inverted before computing
the time and transverse derivatives at fixed physical coordinates.
The longitudinal relation stays undivided even as the spacing vanishes.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open FullAtlas (event)
open Divergence (dt)
open PressureRows (dy Eigen)
open PressureWord.Top.Joint.Fiber (pressureArgs)
open PressureWord.Top.Joint.Fiber.Roof (angle_in place inset_eq open_sub_closed open_slab)
open PressureWord.Top.Joint.Fiber.Lifted (axes row point point_deriv)
open PressureWord.Sobolev (poleMatrix pole graphSpeed)
open GraphVector.FixedWall (atLabel_angle)

variable {δ r : ℝ} {T : Angles → ℝ} {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    {q : Chart} {sol : Point → State}

def cartesianImage (T : Angles → ℝ) (Φ : X → ℝ) (v : X) : Point :=
  event (T v.2.1+v.1) (Φ v) v.2.1

theorem image_deriv (g : ContDiff ℝ 1 T) {y : X}
    (s : DifferentiableAt ℝ Φ y) :
    DifferentiableAt ℝ (cartesianImage T Φ) y ∧
    ∀ p, fderiv ℝ (cartesianImage T Φ) y p =
      axes ((shiftRate T y.2.1 p).1,p.2.1,fderiv ℝ Φ y p) := by
  let A := (ContinuousLinearMap.fst ℝ Angles ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (Angles × ℝ))
  let u := fun x : X => (((place T x).1,A x,Φ x) : X)
  have h : cartesianImage T Φ = point 0 ∘ u := by
    funext x
    change event (T x.2.1+x.1) (Φ x) x.2.1 = atLabel (0+(place T x).1) (Fin.cases (Φ x) (A x))
    rw [atLabel_angle,zero_add,place,inset_eq]
    rfl
  have p := ((ContinuousLinearMap.fst ℝ ℝ (Angles × ℝ)).hasFDerivAt.comp y
    ((PressureWord.Top.Joint.Fiber.Roof.place_smooth
      g).differentiable (by decide) y).hasFDerivAt)
  have d := (point_deriv 0 (u y)).comp y
    (p.prodMk ((A.hasFDerivAt (x := y)).prodMk s.hasFDerivAt))
  rw [h]
  refine ⟨d.differentiableAt,?_⟩
  intro p'
  rw [d.fderiv]
  change axes ((fderiv ℝ (place T) y p').1,A p',fderiv ℝ Φ y p') = _
  rw [place_derivative (g.differentiable le_rfl)]
  rfl

theorem column_chain (g : ContDiff ℝ 1 T)
    (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (read : ∀ x ∈ openStrip (-r) r δ, (F x).1 = sol (cartesianImage T Φ x))
    {y : X} (hy : y ∈ openStrip (-r) r δ)
    (su : DifferentiableAt ℝ sol (cartesianImage T Φ y))
    (axis : ∀ p, fderivWithin ℝ Φ (closedStrip (-r) r δ) y p =
        row q.e (F y) (shiftRate T y.2.1 p) ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y p = G y (shiftRate T y.2.1 p)) :
    ∀ p, (G y p).1 = fderiv ℝ sol (cartesianImage T Φ y)
      (axes (p.1,p.2.1,row q.e (F y) p)) := by
  have op := (isOpen_Ioo.prod (open_slab _ _)).mem_nhds hy
  have nh : closedStrip (-r) r δ ∈ 𝓝 y := mem_of_superset op (open_sub_closed _ _ _)
  have mem := open_sub_closed _ _ _ hy
  have x' := ((sx _ mem).contDiffAt nh).differentiableAt (by decide)
  have f' := ((sf _ mem).contDiffAt nh).differentiableAt (by decide)
  obtain ⟨p',eq⟩ := image_deriv g x'
  have d := su.hasFDerivAt.comp y p'.hasFDerivAt
  have germ : (fun x => (F x).1) =ᶠ[𝓝 y] sol ∘ cartesianImage T Φ :=
    eventually_of_mem op fun x hx => read x hx
  have h := (f'.hasFDerivAt.fst).fderiv.symm.trans
    ((germ.fderiv_eq (𝕜 := ℝ)).trans d.fderiv)
  intro p
  let v := unshift T y.2.1 p
  obtain ⟨A,B⟩ := axis v
  have cancel : shiftRate T y.2.1 v = p := shift_cancel _ _ _
  rw [cancel,fderivWithin_of_mem_nhds nh] at A B
  have hj := DFunLike.congr_fun h v
  change (fderiv ℝ F y v).1 =
    fderiv ℝ sol (cartesianImage T Φ y) (fderiv ℝ (cartesianImage T Φ) y v) at hj
  rw [eq,cancel,A,B] at hj
  exact hj

theorem row_normal (e : Eigen) (w : Q) :
    row e w ea = w.2.1.1 := by
  change (ValueRate.rhs (PressureWord.symbols e) w).2 * 0 + w.2.1.1 * 1 + w.2.1.2 0 * 0 + w.2.1.2 1 * 0 = _
  simp

theorem row_time (q : Chart) (w : Q) :
    row q.e w et = graphSpeed q w := by
  change graphSpeed q w * 1 + w.2.1.1 * 0 + w.2.1.2 0 * 0 + w.2.1.2 1 * 0 = _
  simp

theorem row_side (e : Eigen) (w : Q) (j : Fin 2) :
    row e w (angle_in (Pi.single j 1)) = w.2.1.2 j := by
  change (ValueRate.rhs (PressureWord.symbols e) w).2 * 0 + w.2.1.1 * 0 + w.2.1.2 0 * (Pi.single j 1 : Angles) 0 +
    w.2.1.2 1 * (Pi.single j 1 : Angles) 1 = _
  fin_cases j <;> simp [Pi.single_apply]

theorem resolve_columns {D : Point →L[ℝ] State} {w : Q} {H : X →L[ℝ] Q}
    (chain : ∀ p, (H p).1 = D (axes (p.1,p.2.1,row q.e w p))) :
    (H ea).1 = w.2.1.1 • D db ∧
    D dt = (H et).1 - graphSpeed q w • D db ∧
    ∀ j, D (dy j) = (H (angle_in (Pi.single j 1))).1 - w.2.1.2 j • D db := by
  have read (p : X) : axes p =
      p.1 • dt + p.2.2 • db + p.2.1 0 • dy 0 + p.2.1 1 • dy 1 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [chain,read,row_normal]
    simp [ea]
  · rw [chain,read,row_time]
    simp [et]
  · intro j
    rw [chain,read,row_side]
    change D _ = D ((0:ℝ) • dt + w.2.1.2 j • db +
      (Pi.single j 1 : Angles) 0 • dy 0 + (Pi.single j 1 : Angles) 1 • dy 1) - _
    fin_cases j <;> simp [Pi.single_apply]

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.column_chain
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.resolve_columns
