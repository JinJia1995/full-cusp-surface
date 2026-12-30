import MHDFourCusp.GeneralPencilNear

/-!
# Uniform control of the pressure row on any closed branch disk
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below slab)
open PressureRows (Eigen)
open scoped ContDiff

variable {ε t₀ κ c k A r B R H : ℝ} {q₀ : Chart} {a b : Strip.Point 2}
    {i : Family} {w : Budget} {T : Angles → ℝ} {Y : Angles → Point}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}

variable {U₀ : State} {e₀ : Eigen}

def localRows (U₀ : State) (B R : ℝ) : Set Q :=
  Metric.closedBall (0:Q) B ∩ pressureArgs ⁻¹' Metric.closedBall (U₀,0) R

theorem row_cost_at (ε B : ℝ) (s : BranchBounds e₀ U₀ R H) :
    ∃ L, Products.Derivatives (localRows U₀ B R) 10 L (Lifted.row (e₀.scaled ε)) := by
  have c : Continuous pressureArgs :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have compact : IsCompact (localRows U₀ B R) :=
    (isCompact_closedBall _ _).inter_right ((isCompact_closedBall _ _).isClosed.preimage c)
  refine Products.finite_cost compact ?_ _
  intro z hz
  have hz₀ := s.spectral (pressureArgs z) hz.2
  exact Lifted.row_smooth (symbol_regular hz₀.domain hz₀.speed
    (hz₀.vector.const_smul ε))

theorem CenteredPencil.position_cost_at (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    {L : ℝ} (started : 0 < t₀)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (g : Continuous T)
    (sm : ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field v)
    (bound : ∀ v ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 12 →
      ‖iteratedFDeriv ℝ j h.field v‖ ≤ B)
    (range : ∀ v ∈ below T (a 0) (b 0), pressureArgs (h.field v) ∈ Metric.closedBall (U₀,0) R)
    (cost : Products.Derivatives (localRows U₀ B R) 10 L (Lifted.row q₀.e)) :
    ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ 11 h.position v ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 11 →
        ‖iteratedFDeriv ℝ j h.position v‖ ≤ (Nat.factorial 10:ℝ)*L*(max 1 B)^10 := by
  let U := below T (a 0) (b 0)
  have op : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((Roof.open_slab _ _).preimage continuous_snd))
  have ok (v) (hv : v ∈ U) : h.field v ∈ localRows U₀ B R := by
    refine ⟨Metric.mem_closedBall.mpr ?_,range _ hv⟩
    rw [dist_zero_right,← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := h.field) (x := v)]
    exact bound _ hv 0 (by decide)
  have f (v) (hv : v ∈ U) : ContDiffAt ℝ 10 h.field v :=
    (sm v hv).of_le (by decide)
  have r (v) (hv : v ∈ U) : ContDiffAt ℝ 10 (Lifted.row q₀.e) (h.field v) :=
    (cost.smooth _ (ok _ hv)).of_le (by decide)
  have step (v) (hv : v ∈ U) := h.position_deriv started lo up g hv
  have reg : ContDiffOn ℝ (10+1) h.position U := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen op).mpr ⟨?_,by simp,?_⟩
    · exact fun v hv => (step _ hv).differentiableAt.differentiableWithinAt
    · have smooth : ContDiffOn ℝ 10 (Lifted.row q₀.e ∘ h.field) U :=
        fun v hv => ((r _ hv).comp v (f _ hv)).contDiffWithinAt
      exact smooth.congr fun v hv => (step v hv).fderiv
  intro v hv
  refine ⟨(reg v hv).contDiffAt (op.mem_nhds hv),?_⟩
  have germ : fderiv ℝ h.position =ᶠ[𝓝 v] Lifted.row q₀.e ∘ h.field := by
    filter_upwards [op.mem_nhds hv] with y hy
    exact (step _ hy).fderiv
  intro j hj top
  cases j with
  | zero => omega
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv,Roof.deriv_germ germ]
    exact Roof.local_cost (N := 10) (f _ hv) (r _ hv) cost.pos (le_max_left 1 B)
      (cost.bound _ (ok _ hv))
      (fun j _ hj => (bound v hv j (by omega)).trans (le_max_right 1 B)) n (by omega)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.row_cost_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CenteredPencil.position_cost_at
