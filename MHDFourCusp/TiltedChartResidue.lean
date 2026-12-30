import MHDFourCusp.PressureSymbols
import MHDFourCusp.PressureEigenScale
import MHDFourCusp.TiltedJointCubic
import ValueRate
import GraphBound

/-!
# Physical gradient and polarization on a singular pressure path

The residual V stays finite in the packed state. Neither an eigenvector
limit nor a blow-up hypothesis is needed. The differentiated coordinate
condition identifies the projected Cartesian derivative exactly.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open PressureRows (Chart Eigen D db)
open Divergence (dt)
open MaterialShrink (normalUnits)
open scoped ContDiff

variable {e : Eigen} {q : Chart} {K W : Set Q} {ε : ℝ}

/-- The scaled compact set controls the *unscaled* physical equation.
In particular the speed stays bounded even as J goes to zero. -/
theorem physical_range (he : ε ≠ 0) (reg : NormalRows.Region (symbols e) K W) :
    ∃ C : Set Q, IsCompact C ∧ (∀ z ∈ C, (symbols (e.scaled ε)).RegularAt z) ∧
      ∀ z : Q, normalUnits ε z ∈ K → z ∈ C := by
  refine ⟨normalUnits ε⁻¹ '' K,reg.compact.image (normalUnits ε⁻¹).continuous,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have h := reg.smooth z (reg.inside hz)
    refine ⟨?_,h.Λ,h.M,h.D⟩
    exact contDiffAt_const.smul h.R
  · intro z hz
    refine ⟨_,hz,?_⟩
    change (z.1,z.2.1,(ε⁻¹)⁻¹ • ε⁻¹ • z.2.2) = z
    rw [inv_inv,smul_inv_smul₀ he]

theorem position_speed {x : Point} (h : Smooth q x) :
    D dt q.Φ x = (ValueRate.rhs (symbols q.e) (state q x)).2 :=
  h.valid.germ.self_of_nhds.values.1

theorem cartesian_gradient {x : Point} (h : Smooth q x) :
    q.J x • D db q.u (q.graph x) = D db q.U x ∧
    q.e.ℓ (D db q.u (q.graph x)) = (q.J x)⁻¹ := by
  have hj := h.valid.positive.ne'
  have hh : D db q.u (q.graph x) = (q.J x)⁻¹ • D db q.U x := by
    rw [← Chart.physical_quot (h.graph.differentiableAt (by simp))
      (h.physical.differentiableAt (by simp)) hj,← Chart.F_eq hj]
    rfl
  rw [hh,smul_inv_smul₀ hj,map_smul,(h.valid.gauge db).self_of_nhds,
    PressureRows.label_b,smul_eq_mul,mul_one]
  exact ⟨rfl,rfl⟩

/-- Along a vanishing-spacing path this is an actual Cartesian
derivative of the original field evaluated at the graph points. -/
theorem residue {p : ℝ → Point} {T : ℝ} {z : Q}
    (hs : ∀ᶠ s in 𝓝[<] T, Smooth q (p s))
    (hl : Tendsto (fun s => state q (p s)) (𝓝[<] T) (𝓝 z))
    (hv : (symbols q.e).RegularAt z) (hz : z.2.1.1 = 0) :
    Tendsto (fun s => q.J (p s) • D db q.u (q.graph (p s))) (𝓝[<] T)
      (𝓝 (q.e.vector (z.1,z.2.1.2))) ∧
    Tendsto (fun s => q.e.ℓ (D db q.u (q.graph (p s)))) (𝓝[<] T) atTop := by
  have hj : Tendsto (fun s => q.J (p s)) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hs.mono fun _ h => h.valid.positive⟩
    simpa only [hz] using hl.snd_nhds.fst_nhds.fst_nhds
  have hR : Tendsto (fun s => q.e.vector (q.args (p s))) (𝓝[<] T)
      (𝓝 (q.e.vector (z.1,z.2.1.2))) :=
    hv.R.continuousAt.tendsto.comp (hl.fst_nhds.prodMk_nhds hl.snd_nhds.fst_nhds.snd_nhds)
  have hV : Tendsto (fun s => q.J (p s) • q.V (p s)) (𝓝[<] T) (𝓝 (0:State)) := by
    simpa only [zero_smul] using
      (show Tendsto (fun s => q.J (p s)) (𝓝[<] T) (𝓝 0) from hj.mono_right nhdsWithin_le_nhds).smul
        hl.snd_nhds.snd_nhds.fst_nhds
  constructor
  · rw [← add_zero (q.e.vector _)]
    refine (hR.add hV).congr' ?_
    filter_upwards [hs] with s h
    exact (Chart.F_eq h.valid.positive.ne').trans (cartesian_gradient h).1.symm
  · exact (tendsto_inv_nhdsGT_zero.comp hj).congr' (hs.mono fun _ h => (cartesian_gradient h).2.symm)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
