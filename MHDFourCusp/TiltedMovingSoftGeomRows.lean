import MHDFourCusp.TiltedMovingSoftTame
import MHDFourCusp.TiltedGeometryPaidRows

/-!
# Tilted geometric rows with independent positive spacing
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open Top.LowerMaterial
open Top.Joint.Higher (plainRaw plainSize plainDensity plain_geometry_and_state)
open scoped ContDiff
open Top (lowerClockSlope entranceWordColumn geometricCurlWork)
open PressureEnergy (Graph Col)
theorem geometry_rows_family_at (e : Eigen) (K : Set Q) (U : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (q : Chart) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      let z := LowerMatrix.normalized ε ∘ state q ∘ F
      x ∈ A → -(1/2:ℝ) ≤ ε * ψ x → (∑ i, |Top.lowerClockSlope t g x i|) ≤ 1/4 →
      0 < m → m ≤ 1 → 0 < q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      Smooth q p → z x ∈ K → (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y)) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 → m ^ low β * ‖jet β z x‖ ≤ U) →
      ∀ α : Word, 0 < α.length → α.length ≤ N →
        let X := PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g α) p
        let r := assemble (StripNorm.rowError (Top.c q p) X)
        m^(power α+3/10) * (Real.sqrt (q.J p) * ‖scaleRows 1 ε r‖) ≤
          C * plainSize q F ε N m x := by
  have hu : 0 ≤ U := zero_le_one.trans hU
  obtain ⟨G,B,Γ,hclock⟩ := row_clock_family t Ξ (N+1) hA
  obtain ⟨CF,CO,_,_,L,hcomp,_,_,hL,hbound⟩ :=
    row_uniform_constants e N U G hK hr hu
  have hP : 0 ≤ rowMaskCost := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hΓ : 0 ≤ max 0 Γ := le_max_left _ _
  have hB : 0 ≤ max U B := hu.trans (le_max_left _ _)
  let C := geometryRowCost N U CF CO rowMaskCost (max 0 Γ) L (max U B)
  have hC : 0 ≤ C := by
    have hF := hcomp.force_nonneg
    have hO := hcomp.op_nonneg
    unfold C geometryRowCost rowSourceCost
    positivity
  refine ⟨C,hC,?_⟩
  intro ψ hmem h₀ hb₀
  have hψ := hmem.smooth
  have hclock := hclock ψ hmem
  intro q d₀ x m ε g F p z hx hx₀ htilt hm hm₁ hmin hJ he he₁ heq hq hk hreg hLow α hα₀ hα X r
  obtain ⟨hgs,hgi,hi,hdt,hdb⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hx₀
  obtain ⟨hv,hz,hD⟩ := normal_curl_regular q t d₀ g x ht hgs hgi hi hq
  let a := lowerClockSlope t g
  have hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧ D db g y = 0 ∧ g y ≠ 0 := by
    have hglobal : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hψ)
    filter_upwards [hdt,hdb,hi] with y hy₁ hy₂ hy₃
    exact ⟨hglobal.differentiable (by simp) y,hy₁,hy₂,hy₃.1⟩
  have ha : ContDiffAt ℝ ∞ a x := clock_slope_smooth t g hgs
  have ha' : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x := contDiffAt_pi.mp ha
  have hzn : ContDiffAt ℝ ∞ z x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hgn : 1/2 ≤ g x := by unfold g lowerLapse; linarith only [hx₀]
  have hG : g x ≤ G := (le_abs_self _).trans (hclock.lapse he.le he₁ hx)
  have hstep (i : Index) : ‖step i (fun y => (z y,g y,a y)) x‖ ≤ max U B := by
    obtain ⟨h₁,h₂⟩ := hclock.derivative he.le he₁ hx i
    exact row_parameter_step z g a x i hN (hzn.differentiableAt (by simp))
      (hgs.differentiableAt (by simp)) (ha.differentiableAt (by simp)) hLow h₁ h₂
  have hznT := plain_weak_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  have hj : 0 < q.J p := hmin
  have hT : 0 ≤ plainSize q F ε N m x / (ε * Real.sqrt (q.J p)) :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have h := geometry_row_estimate e z g a x α N hm hm₁ hT he.le he₁ hu hP
    hΓ hL hB hα₀ hα hgs hi.self_of_nhds.1 ha' hzn (hr _ hk) hk hcomp hznT row_mask_bound
    (fun ν β hβ => (hclock.branches he.le he₁ hx hgn htilt ν β hβ).trans (le_max_right _ _))
    (hbound (z x,g x,a x) hk hgn hG htilt).2.2 (fun i _ => hstep i)
  have heq' := geometry_row_identity q e t d₀ g x α ε he heq ht hb hy hg hv hi hz hgs ha'
    (hD α) hreg
  unfold r X
  rw [heq']
  exact geometry_row_price he hj h

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_rows_family_at
