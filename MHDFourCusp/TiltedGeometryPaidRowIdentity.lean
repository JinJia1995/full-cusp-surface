import MHDFourCusp.TiltedGeometryPaidRowUnits

/-! The normalized equation is differentiated only after identifying it
on a neighbourhood. In particular, the weights and tests are frozen
at the evaluation point. -/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange HasD)
open Divergence (dt)
open Top (lowerClockSlope entranceWordColumn)
open Top.LowerMaterial
open scoped ContDiff

theorem geometry_row_identity (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ε : ℝ) (he : 0 < ε) (heq : q.e = e.scaled ε)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧ D db g y = 0 ∧ g y ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hgs : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let zN := LowerMatrix.normalized ε ∘ state q ∘ F
    let θ : Point → InterceptParam := fun y => (zN y,g y,lowerClockSlope t g y)
    let X := PressureEnergy.Graph.diff (entranceWordColumn q t d₀ g α) p
    scaleRows 1 ε (assemble (StripNorm.rowError (Top.c q p) X)) =
      normalizedSource e zN g (lowerClockSlope t g) x α ε -
        remainingTime α (tiltedCoeff e ∘ θ) (fun y => ε • zN y) x := by
  intro F p zN θ X
  obtain ⟨hd,ht₀,hb₀,hgn⟩ := hg.self_of_nhds
  let z := state q ∘ F
  let Y := fun y => ε • zN y
  let P := entrancePressureOperator q t d₀ g
  let A := tiltedCoeff e ∘ θ
  have hn : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hθ : ContDiffAt ℝ ∞ θ x := hn.prodMk (hgs.prodMk (contDiffAt_pi.mpr ha))
  have hA : ContDiffAt ℝ ∞ A x := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hu (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hY : inputUnits ε ∘ z = Y := by
    funext y
    change inputUnits ε (z y) = ε • LowerMatrix.normalized ε (z y)
    rcases z y with ⟨v,k,w⟩
    simp [inputUnits_apply,LowerMatrix.normalized,smul_smul,he.ne']
  have hYs : ContDiffAt ℝ ∞ Y x := contDiffAt_const.smul hn
  have hPA : ∀ᶠ y in 𝓝 x, ∀ ξ : Grad Q, scaleRows 1 ε (P y ξ) = A y (gradientUnits ε ξ) := by
    filter_upwards [hr] with y hy' ξ
    have hh := geometry_tilted_units e (θ y) ε he.ne' hy' ξ
    change scaleRows 1 ε ((operator (e.scaled ε) (SmallFrozen.scaleQ ε (zN y))).comp
      (physicalTiltedArrayCLM (θ y).2.1 (θ y).2.2) ξ) = _ at hh
    rw [hu y,← heq] at hh
    exact hh
  have hzd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ z y :=
    ((hz.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  let M := (ε*ε) • ContinuousLinearMap.id ℝ Rows
  have hEq : (fun y => A y (gradient Y y)) =ᶠ[𝓝 x] fun y => M ((forcing e ∘ zN) y) := by
    filter_upwards [hr,hPA,hzd,entrance_forcing_germ q t d₀ g x ht hb hy hg hv]
      with y hreg htransfer hz' hforce
    have hgrad : gradient Y y = gradientUnits ε (gradient z y) := by
      rw [← hY]
      funext i
      exact ((HasD.eval hz' (Cartesian.e i)).linear (inputUnits ε)).value
    have hf := geometry_forcing_units e (zN y) ε he.ne' hreg
    rw [hu y,← heq] at hf
    change P y (gradient z y) = forcing q.e (z y) at hforce
    rw [hgrad,← htransfer,hforce]
    exact hf
  have hj := leibniz hA (gradient_smooth hYs) α
  rw [separate,commute_gradient hYs α,singletons (gradient_smooth hYs),row_singles_decompose] at hj
  have hE := eq_sub_of_add_eq (hj.symm.trans (jet_congr hEq α).self_of_nhds)
  rw [jet_linear ((forcing_smooth hr.self_of_nhds).comp x hn) M α] at hE
  have hmain : assemble (StripNorm.rowError (Top.c q p) X) =
      P x (gradient (jet α z) x) := by
    change _ = (operator q.e (state q p)) (physicalTiltedArrayCLM (g x)
      (lowerClockSlope t g x) (gradient (jet α z) x))
    rw [physicalTiltedArrayCLM_apply]
    exact entrance_word_pressure_operator q t d₀ g x α ht hb hy hd ht₀ hb₀ hi hL
  have hgrad : gradientUnits ε (gradient (jet α z) x) = gradient (jet α Y) x := by
    rw [← commute_gradient hz,← commute_gradient hYs]
    funext i
    rw [gradientUnits_apply,jet_gradient hz,jet_gradient hYs,← jet_cons i α z,
      ← jet_cons i α Y,← hY]
    exact (jet_linear hz (inputUnits ε) _).symm
  rw [hmain,hPA.self_of_nhds,hgrad,hE]
  let T := remainingTime α A Y x
  let R := (ε*ε) • jet α (forcing e ∘ zN) x
  change R - (rowSingles α A Y x + T + terms 2 α A (gradient Y) x) =
    R - terms 2 α A (gradient Y) x - rowSingles α A Y x - T
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
