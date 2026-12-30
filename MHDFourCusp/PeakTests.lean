import MHDFourCusp.PeakLow
import MHDFourCusp.PeakModel

/-!
# Quadratic confinement of the moving minimum on a compact family
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {D δ : ℝ}

def Confined (i : Family) (x t : ℝ) : Prop :=
  curvature/4 * (x-a₀ i)^2 ≤ pureSlope i x + peak ∧ t ≤ τ₀+1

theorem confine :
    ∃ η > (0:ℝ), ∀ i x t, dist x (a₀ i) < η → dist t τ₀ < η → Confined i x t := by
  have h (i : Family) : ∃ r > (0:ℝ), ∀ x, dist x (a₀ i) < r →
      curvature/4 * (x-a₀ i)^2 ≤ pureSlope i x + peak := by
    obtain ⟨_,_,g⟩ := taylor_at i
    obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp g
    exact ⟨r,hr,fun x hx => (s (Metric.mem_ball.mpr hx)).1⟩
  choose d hd a using h
  obtain ⟨η,hη,le⟩ := Prescribed.common_radius d hd
  refine ⟨min η 1,lt_min hη one_pos,?_⟩
  intro i x t hx ht
  refine ⟨a i x ((lt_min_iff.mp hx).1.trans_le (le i)),?_⟩
  rw [Real.dist_eq] at ht
  linarith only [(abs_lt.mp (lt_min_iff.mp ht).2).2]

theorem SmoothFamily.tests [CompactSpace I] (h : SmoothFamily V D) :
    ∃ a > (0:ℝ), ∀ s, (∀ x, |V s x| ≤ a) →
      ∃ x τ, InitialTest (background b₀) (data (V s)) x τ ∧
        ∀ i, Confined i (x i) (τ i) := by
  obtain ⟨η,hη,c⟩ := confine
  obtain ⟨δ,hδ,g⟩ := stable hη
  obtain ⟨a,ha,l⟩ := h.small 3 hδ
  refine ⟨a,ha,?_⟩
  intro s hs
  obtain ⟨x,τ,hm,close⟩ := g _ (h.smooth s) (h.compact s) (l s hs)
  exact ⟨x,τ,hm,fun i => c i _ _ (close i).1 (close i).2⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.confine
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.tests
