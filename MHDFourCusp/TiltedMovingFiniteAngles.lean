import MHDFourCusp.TiltedMovingCoefficient
import MHDFourCusp.TiltedMovingClosed

/-!
# Actual incoming directions at critical angles of the time graph

The entry angle is taken on the upper face of the common strip. In
these coordinates the physical time changes with the angle. The extra
term is kept until stationarity of the time graph is available.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 8700
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X ea et)
open PressureRows (Args Eigen db)
open Roof (closedStrip)
open Collar (fixedEigen)
open scoped ContDiff

namespace Wave

private theorem shifted_direction (e : Eigen) (u : Q) (hJ : u.2.1.1 = 0)
    (T : Angles → ℝ) (z : Angles) (j : Fin 2) (s : ℝ) :
    Lifted.row e u (0 + fderiv ℝ T z (Pi.single j 1),Pi.single j 1,s) =
      u.2.1.2 j + e.speed (pressureArgs u) * angularGradient T z j := by
  change (e.speed (pressureArgs u) - u.2.1.1 * ((symbols e).coeff u).σ) *
    (0 + fderiv ℝ T z (Pi.single j 1)) + u.2.1.1 * s +
    u.2.1.2 0 * (Pi.single j 1 : Angles) 0 + u.2.1.2 1 * (Pi.single j 1 : Angles) 1 = _
  fin_cases j <;> simp [hJ,angularGradient,Pi.single_apply] <;> ring

theorem top_gradient {r δ ε : ℝ} {i : Family} {T L Y : Angles → ℝ}
    {Φ : X → ℝ} {F : X → Q}
    (hδ : 0 < δ) (inside : ∀ z, L z ∈ Ioo (-r) r)
    (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (sl : ContDiff ℝ 10 L)
    (der : ∀ y ∈ closedStrip (-r) r δ, ∀ p : X,
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y p =
        Lifted.row ((fixedEigen i).scaled ε) (F y)
          (p.1+fderiv ℝ T y.2.1 p.2.1,p.2))
    (contact : ∀ z, (F (0,z,L z)).2.1.1 = 0) (value : ∀ z, Y z = Φ (0,z,L z))
    (z : Angles) :
    let u := F (0,z,L z)
    angularGradient Y z = u.2.1.2 + (fixedEigen i).speed (pressureArgs u) • angularGradient T z := by
  intro u
  let h : Angles → X := fun w => (0,w,L w)
  let d : Angles →L[ℝ] X := (0 : Angles →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.id ℝ Angles).prod (fderiv ℝ L z))
  have path : HasFDerivAt h d z := (hasFDerivAt_const (x := z) (c := (0:ℝ))).prodMk
    ((hasFDerivAt_id _).prodMk ((sl.differentiable (by decide) z).hasFDerivAt))
  have maps : MapsTo h univ (closedStrip (-r) r δ) :=
    fun w _ => ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,inside w⟩
  have membrane := (sx.differentiableOn (by decide) _ (maps (mem_univ z))).hasFDerivWithinAt
  have composed := hasFDerivWithinAt_univ.mp
    (membrane.comp z path.hasFDerivWithinAt maps)
  have eq : Y = Φ ∘ h := funext value
  funext j
  change fderiv ℝ Y z (Pi.single j 1) = _
  rw [eq,composed.fderiv,ContinuousLinearMap.comp_apply,der _ (maps (mem_univ z))]
  exact shifted_direction _ _ (contact z) T z j (fderiv ℝ L z (Pi.single j 1))

theorem gradient_zero {T : Angles → ℝ} {z : Angles} (h : IsLocalMin T z) :
    angularGradient T z = 0 := by
  funext j
  simp [angularGradient,h.fderiv_eq_zero]

theorem first_gradient {T Y : Angles → ℝ} {z : Angles} {i : Family} {u : Q}
    (h : IsLocalMin T z)
    (identity : angularGradient Y z =
      u.2.1.2 + (fixedEigen i).speed (pressureArgs u) • angularGradient T z)
    (reg : (fixedEigen i).Regular (pressureArgs u)) :
    let x := pressureArgs u
    angularGradient Y z = u.2.1.2 ∧
    residue i x (angularGradient T z) db p =
      -(gamma * x.1 p) / (length (angularGradient Y z) * derivative i x) := by
  intro x
  rw [gradient_zero h,smul_zero,add_zero] at identity
  refine ⟨identity,?_⟩
  rw [gradient_zero h,identity]
  exact pressure_coefficient reg

theorem first_pressure {T Y : Angles → ℝ} {z : Angles} {i : Family} {u : Q}
    {sol : Point → State} {path : ℝ → Point}
    (h : IsLocalMin T z)
    (identity : angularGradient Y z =
      u.2.1.2 + (fixedEigen i).speed (pressureArgs u) • angularGradient T z)
    (reg : (fixedEigen i).Regular (pressureArgs u))
    (gradient : Tendsto (fun t => (T z-t) • fderiv ℝ sol (path t))
      (𝓝[<] (T z)) (𝓝 (residue i (pressureArgs u) (angularGradient T z)))) :
    let x := pressureArgs u
    angularGradient Y z = x.2 ∧
    Tendsto (fun t => (T z-t) * fderiv ℝ sol (path t) db p) (𝓝[<] (T z))
      (𝓝 (-(gamma*x.1 p)/(length x.2 * derivative i x))) := by
  intro x
  obtain ⟨direction,pressure⟩ := first_gradient h identity reg
  rw [direction] at pressure
  refine ⟨direction,?_⟩
  change residue i x (angularGradient T z) db p =
    -(gamma*x.1 p)/(length x.2 * derivative i x) at pressure
  rw [← pressure]
  exact (coord p).continuous.continuousAt.tendsto.comp (gradient.eval_const db)

#print axioms first_pressure
#print axioms top_gradient
#print axioms first_gradient
end Wave
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

