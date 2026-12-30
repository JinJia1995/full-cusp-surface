import MHDFourCusp.GeneralPhysicalProfileLimit

/-!
# The signed pressure identity for the derivative of the original solution
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Eigen Args db)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (past since angle_in)
open PressureWord.Top.Joint.Fiber.Wave.Signed (derivative amplitude physicalColumn numerator covector residue)
open CartesianEnergy.FiniteLimit
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {i : Family} {n : ℕ} {b : PencilBounds} {c : IncomingBounds} {e : Eigen}
    {C : Set (PencilBounds × IncomingBounds)} {A B β ε t₀ : ℝ} {T Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → PressureWord.Q} {G : X → X →L[ℝ] PressureWord.Q} {z : Angles}

theorem along_label {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    {δ r t a : ℝ} (h : ContDiffOn ℝ 10 f (past T (-r) r δ))
    (ht : t ∈ Ioc (T z-δ) (T z)) (ha : a ∈ Ioo (-r) r) :
    HasDerivAt (fun w => f (t,z,w)) (partialOn (past T (-r) r δ) ea f (t,z,a)) a := by
  let path := fun w => ((t,z,w) : X)
  have maps : MapsTo path (Ioo (-r) r) (past T (-r) r δ) :=
    fun w hw => ⟨⟨by change -δ < t-T z; linarith only [ht.1],sub_nonpos.mpr ht.2⟩,hw⟩
  have line : HasDerivAt path ea a :=
    (hasDerivAt_const a t).prodMk ((hasDerivAt_const a z).prodMk (hasDerivAt_id' a))
  have d := (h.differentiableOn (by decide) _ (maps ha)).hasFDerivWithinAt
  exact (d.comp_hasDerivWithinAt a line.hasDerivWithinAt maps).hasDerivAt (isOpen_Ioo.mem_nhds ha)

/-- The chain rule holds on the full open label interval, including both
endpoints of the smaller interval in the statement of the theorem. -/
theorem pressure_ray {δ r t a w D : ℝ} {f : X → ℝ} {q : X → State}
    (sf : ContDiffOn ℝ 10 f (past T (-r) r δ))
    (sq : ContDiffOn ℝ 10 q (past T (-r) r δ))
    (ht : t ∈ Ioo (T z-δ) (T z)) (ha : a ∈ Ioo (-r) r)
    (live : ∀ u ∈ Ioo (-r) r, let x := event t (f (t,z,u)) z
      x ∈ v.dom ∧ DifferentiableAt ℝ v.sol x ∧ q (t,z,u) = v.sol x ∧ q (t,z,u) p = w*(u+D)) :
    let x := (t,z,a)
    let y := event t (f x) z
    let W := past T (-r) r δ
    let J := partialOn W ea f x
    let R := partialOn W ea q x
    y ∈ v.dom ∧ R = J • fderiv ℝ v.sol y db ∧ J * (fderiv ℝ v.sol y db) p = w := by
  intro x y W J R
  obtain ⟨mem,smooth,_⟩ := live a ha
  have df := along_label sf (Ioo_subset_Ioc_self ht) ha
  have dq := along_label sq (Ioo_subset_Ioc_self ht) ha
  have phys : HasDerivAt (fun b => v.sol (event t b z)) (fderiv ℝ v.sol y db) (f x) :=
    smooth.hasFDerivAt.comp_hasDerivAt (f x) (Terminal.event_label _ _ _)
  have chain : HasDerivAt (fun b => q (t,z,b)) (J • fderiv ℝ v.sol y db) a := by
    apply (phys.scomp a df).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact (live b hb).2.2.1
  have projection : HasDerivAt (fun b => q (t,z,b) p) (R p) a :=
    (coord p).hasFDerivAt.comp_hasDerivAt a dq
  have unit : HasDerivAt (fun b => q (t,z,b) p) w a := by
    have affine : HasDerivAt (fun b => w*(b+D)) w a := by
      simpa only [mul_one] using ((hasDerivAt_id' a).add_const D).const_mul w
    apply affine.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact (live b hb).2.2.2
  have rule : R = J • fderiv ℝ v.sol y db := dq.unique chain
  have hp := projection.unique unit
  rw [rule,PiLp.smul_apply,smul_eq_mul] at hp
  exact ⟨mem,rule,hp⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.along_label
#print axioms MHDFourCusp.MHD.General.Comparison.pressure_ray

