import MHDFourCusp.TiltedRestart27ClockDerivative
import MHDFourCusp.TiltedRestart27Normal
import MHDFourCusp.TiltedMovingFlatCost

/-!
# Differential of the time translation on the incoming graph

In coordinates (s,z,a) the physical time is T(z)+s.
The extra term in an angular derivative is retained until the
physical Cartesian gradient is recovered.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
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

open PressureWord.Top.Joint.Fiber (pressureArgs)
open PressureWord.Top.Joint.Fiber.Roof (Base place below)
open PressureWord.Top.Joint.Fiber.Lifted (row row_smooth)
open PressureWord.Top.Joint.Collar (common_spectrum)
open PressureWord (symbol_regular)

def shiftRate (T : Angles → ℝ) (z : Angles) (p : X) : X :=
  (p.1+fderiv ℝ T z p.2.1,p.2)

def unshift (T : Angles → ℝ) (z : Angles) (p : X) : X :=
  (p.1-fderiv ℝ T z p.2.1,p.2)

theorem shift_cancel (T : Angles → ℝ) (z : Angles) (p : X) :
    shiftRate T z (unshift T z p) = p := by simp [shiftRate,unshift]

theorem place_derivative {T : Angles → ℝ} (g : Differentiable ℝ T) (x p : X) :
    fderiv ℝ (place T) x p = shiftRate T x.2.1 p := by
  let s := ContinuousLinearMap.snd ℝ ℝ Base
  let time := ContinuousLinearMap.fst ℝ ℝ Base
  let angles := (ContinuousLinearMap.fst ℝ Angles ℝ).comp s
  have d : HasFDerivAt (place T)
      ((time + (fderiv ℝ T x.2.1).comp angles).prod s) x := by
    have der := (time.hasFDerivAt.add ((g x.2.1).hasFDerivAt.comp x angles.hasFDerivAt)).prodMk
      (s.hasFDerivAt (x := x))
    have eq : place T = fun y => (y.1+T y.2.1,y.2) := by
      funext y
      rw [place,PressureWord.Top.Joint.Fiber.Roof.inset_eq,add_comm]
    rw [eq]
    exact der
  rw [d.fderiv]
  rfl

theorem apply_limit {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {L : ι → E →L[ℝ] F} {v : ι → E} {D : E →L[ℝ] F} {w : E}
    (hL : Tendsto L l (𝓝 D)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun j => L j (v j)) l (𝓝 (D w)) := by
  have c : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (c.tendsto (D,w)).comp (hL.prodMk_nhds hv)

theorem row_continuous (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : Q, dist (pressureArgs q) (MHD.rest,0) ≤ (1+M)*ε →
      ContinuousAt (row ((fixedEigen i).scaled ε)) q := by
  obtain ⟨R,H,s⟩ := common_spectrum
  have small : ∀ᶠ ε : ℝ in 𝓝 0, (1+M)*ε < R :=
    (show ContinuousAt (fun e : ℝ => (1+M)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using s.pos)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with ε fee q h
  have mem := s.contains (Metric.mem_closedBall.mpr (h.trans fee.le))
  obtain ⟨_,speed,vector⟩ := s.spec i (pressureArgs q) mem
  exact (row_smooth (symbol_regular (b := (fixedEigen i).scaled ε) (z := q) (s.ambient _ mem) speed (vector.const_smul ε))).continuousAt

variable {δ r : ℝ} {S : ℕ → Angles → ℝ} {T : Angles → ℝ} {y : X}

theorem phase_limit
    (lim : Tendsto (fun j => fderiv ℝ (S j) y.2.1) along (𝓝 (fderiv ℝ T y.2.1))) (p : X) :
    Tendsto (fun j => shiftRate (S j) y.2.1 p) along (𝓝 (shiftRate T y.2.1 p)) :=
  ((lim.eval_const p.2.1).const_add p.1).prodMk_nhds tendsto_const_nhds

theorem attach_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Angles → ℝ} {f : X → E} {L : X →L[ℝ] E}
    (reg : ContDiff ℝ 1 t) (hy : y ∈ openStrip (-r) r δ)
    (step : HasFDerivAt f L (place t y)) (p : X) :
    fderivWithin ℝ (attach t f) (closedStrip (-r) r δ) y p = L (shiftRate t y.2.1 p) := by
  have good : closedStrip (-r) r δ ∈ 𝓝 y :=
    mem_of_superset ((isOpen_Ioo.prod (PressureWord.Top.Joint.Fiber.Roof.open_slab _ _)).mem_nhds hy)
      (PressureWord.Top.Joint.Fiber.Roof.open_sub_closed _ _ _)
  have germ := PressureWord.Top.Joint.Fiber.Roof.attach_germ f t (x := y) hy.1.2
  have comp := step.comp y ((PressureWord.Top.Joint.Fiber.Roof.place_smooth
    reg).differentiable (by decide) y).hasFDerivAt
  rw [fderivWithin_of_mem_nhds good,germ.fderiv_eq (𝕜 := ℝ),comp.fderiv,
    ContinuousLinearMap.comp_apply,place_derivative (reg.differentiable le_rfl)]

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.place_derivative
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.row_continuous
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.attach_axis
