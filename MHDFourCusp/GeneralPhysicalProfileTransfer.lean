import MHDFourCusp.GeneralPhysicalProfileLimit

/-!
# Physical spacing and the characteristic speed at impact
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

/-- Replacing the spacing by the actual label derivative on the incoming
strip preserves the minimizing path and all three uniform limits. -/
theorem CubicProfile.of_eq {τ a d : ℝ} {J J' : X → ℝ} {m xc : ℝ → ℝ} {R : State}
    (h : CubicProfile v ε τ a d B z Φ J R m xc) (he : 0 < ε)
    (ha : a ∈ Ioo (-(ε^8/2)) (ε^8/2))
    (eq : ∀ t ∈ Ioo (τ-ε^50/16) τ, ∀ w ∈ Tube.Labels (ε^8/2), J (t,z,w) = J' (t,z,w)) :
    CubicProfile v ε τ a d B z Φ J' R m xc := by
  obtain ⟨label,center,rate,limits⟩ := h
  have late : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo (τ-ε^50/16) τ :=
    Ioo_mem_nhdsLT (sub_lt_self _ (by positivity))
  refine ⟨label,?_,rate.congr' ?_,?_⟩
  · intro t ht
    obtain ⟨bound,⟨inside,minimal⟩,place⟩ := center t ht
    refine ⟨bound,⟨inside,?_⟩,place⟩
    intro w hw
    exact (eq t ht _ inside).symm.trans_le ((minimal w hw).trans_eq (eq t ht w hw))
  · filter_upwards [late] with t ht
    exact congrArg (fun q => q/(τ-t)) (eq t ht _ (center t ht).2.1.1)
  intro Z hZ
  obtain ⟨mem,j,f,u⟩ := limits Z hZ
  refine ⟨mem,j.congr ?_,f,u⟩
  filter_upwards [late,Zoom.shrinks hZ label d (Icc_mem_nhds ha.1 ha.2)] with t ht small
  intro s hs
  exact congrArg (fun q => q / (Zoom.scale d τ t)^2) (eq t ht _ (small s hs))

/-- Evaluate the time row at zero spacing before converting the homogeneous
speed to the normal (1,-K). -/
theorem contact_speed {Z : PressureWord.Q} (e : Eigen) (ε : ℝ) (h : Z.2.1.1 = 0) :
    Lifted.row (e.scaled ε) Z et = Wave.homogeneous e Z.1 (Wave.normal Z.2.1.2) := by
  change (e.speed (Z.1,Z.2.1.2) -
    Z.2.1.1 * ((PressureWord.symbols (e.scaled ε)).coeff Z).σ) * 1 +
    Z.2.1.1 * 0 + Z.2.1.2 0 * 0 + Z.2.1.2 1 * 0 = _
  rw [Wave.wave_normal,h]
  ring

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CubicProfile.of_eq
#print axioms MHDFourCusp.MHD.General.Comparison.contact_speed

