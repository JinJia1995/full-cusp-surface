import MHDFourCusp.TiltedJointCanonicalLast
import MHDFourCusp.TiltedJointEntryCurvature
import MHDFourCusp.TiltedChartCubic

/-!
# The physical singularity on the standard tilted cell

The margin is chosen only after the width. The field below is exactly
the pressure chart used in the joint estimate. Its Cartesian derivative,
the sign and size of its residue, and the position law at contact are
conclusions, not further assumptions about the terminal face.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (Eigen Axis HasD db dy)
open Divergence (dt)
open PressureEnergy (Box event)
open MHDFourCusp.Terminal (lower lower_pos)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open scoped ContDiff

variable {i : Family} {k : Cut} {b B : Box} {e : Eigen} {K W : Set Q}
    {ε d T B₀ Δ K₀ R A : ℝ}

theorem aperture_margin (i : Family) (hΔ : 0 < Δ) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ Δ*ε^2 ≤ d ∧
      fastFactor i*(51/49)*ε^47 < lower i*Δ^2 := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, Δ*ε^2 < d :=
    (show ContinuousAt (fun x : ℝ => Δ*x^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hd)
  have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, fastFactor i*(51/49)*ε^47 < lower i*Δ^2 :=
    (show ContinuousAt (fun x : ℝ => fastFactor i*(51/49)*x^47) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using mul_pos (lower_pos i) (pow_pos hΔ 2))
  filter_upwards [self_mem_nhdsWithin,(h₁.and h₂).filter_mono nhdsWithin_le_nhds]
    with ε he hp using ⟨he,hp.1.le,hp.2⟩

theorem CanonicalLast.physical (hT : 0 < T) (he : 0 < ε) (hΔ : 0 < Δ)
    (hr : 0 < Δ*ε^2) (hw : Δ*ε^2 ≤ d)
    (small : fastFactor i*(51/49)*ε^47 < lower i*Δ^2)
    (h : k.CanonicalLast (entryBox hr hT.le) i ε T B₀ K)
    (reg : NormalRows.Region (symbols e) K W) (heq : k.q.e = e.scaled ε)
    (hg : Continuous k.g) (ht : k.t dt = 1) (hb : k.t db = 0)
    (hy : ∀ j : Axis, k.t (dy j) = 0) (ho : k.d₀ = B.start • dt)
    (ready : ReadyFace i B k.q d ε K₀) (tr : PressureTrace i B k.q ε R A)
    (curve : ∀ z ∈ Icc B.lo B.hi, ε^5 < Hierarchy.curvature k.q (event B.start z)) :
    let b := entryBox hr hT.le
    ∃ G : Cell b → ℝ, LastSpacing i ε 0 T (cutLevel b (k.q.J ∘ k.F))
      (cutMinimum b (k.q.J ∘ k.F)) G ∧ Fiber.PhysicalCusp k.q k.F T G := by
  intro b
  obtain ⟨G,last⟩ := h.last
  obtain ⟨floor,curv⟩ := canonical_entry_curvature hr hT.le hw hb hy ho ready tr
    (h.germs 0 ⟨le_rfl,hT⟩) curve
  have inside (z : Cell b) (hz : G z = 0) : (0:ℝ) ∈ Fiber.span z :=
    Fiber.zero_inside last hT he (lower_pos i) hΔ (by exact le_rfl) (by exact le_rfl)
      small floor hz
  obtain ⟨C,hC,hreg,hmem⟩ := Fiber.physical_range he.ne' reg
  rw [← heq] at hreg
  refine ⟨G,last,Fiber.physical_cusp (q := k.q) (F := k.F) (B₀ := B₀)
    last hT hg hC hreg ?_ h.near h.trace inside curv⟩
  intro s hs z x
  have a : k.Germs x := h.germs s hs z
  have hd := a.lapse.differentiableAt (by simp)
  refine ⟨a.smooth,?_,?_,hmem _ (h.center s hs z)⟩
  · simpa only [F,affineClock,add_zero] using
      (PressureRows.clockChange_time k.t dt k.g x hd ht a.time.self_of_nhds).add
        (HasD.const x dt k.d₀)
  · simpa only [F,affineClock,a.normal.self_of_nhds,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side k.t dt k.g x db hd hb).add (HasD.const x db k.d₀)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.CanonicalLast.physical
