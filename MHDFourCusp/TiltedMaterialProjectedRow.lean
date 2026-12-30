import MHDFourCusp.TiltedMaterialProjection
import MHDFourCusp.TiltedRowIdentity

/-!
# Projecting the actual native equation

The full first-order remainder admits a fixed linear output on each
side of the change of units. The spatial coefficient hits on a time
input are subsequently estimated in the same units as the other
terms, with a loss of only three tenths in the weight.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open PressureEnergy (Graph)
open Divergence (dt)
open Recovery.Product
open SmallFrozen (scaleCoeff scaleQ)
open scoped ContDiff

theorem row_remaining_eq (A : Point → Grad Q →L[ℝ] Rows) (z : Point → Q)
    (x : Point) (α : Word) (R : Rows) (hz : ContDiffAt ℝ ∞ z x) :
    rowSource α A z x R - remainingTime α A z x =
      R - terms 1 α A (gradient z) x := by
  rw [singletons (gradient_smooth hz),row_singles_decompose]
  unfold rowSource remainingTime
  dsimp only
  abel

theorem projected_linear (A B : Point → Grad Q →L[ℝ] Rows) (z Y : Point → Q)
    (x : Point) (α : Word) (ε : ℝ) (L R : Rows →L[ℝ] State) (a b : Rows)
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
    (hz : ContDiffAt ℝ ∞ z x) (hY : inputUnits ε ∘ z = Y)
    (hAB : ∀ᶠ y in 𝓝 x, ∀ ξ : Grad Q, L (A y ξ) = R (B y (gradientUnits ε ξ)))
    (ha : L a = R b) :
    L (rowSource α A z x a - remainingTime α A z x) =
      R (rowSource α B Y x b - remainingTime α B Y x) := by
  let U := gradientUnits ε
  let ev := fun (P : Rows →L[ℝ] State) (ξ : Grad Q) =>
    P.comp (ContinuousLinearMap.apply ℝ Rows ξ)
  have hj (β : Word) (ξ : Grad Q) : L (jet β A x ξ) = R (jet β B x (U ξ)) := by
    have h : (fun y => ev L ξ (A y)) =ᶠ[𝓝 x] (fun y => ev R (U ξ) (B y)) :=
      hAB.mono fun _ hy => hy ξ
    have hh := (jet_congr h β).self_of_nhds
    rw [jet_linear hA (ev L ξ) β,jet_linear hB (ev R (U ξ)) β] at hh
    exact hh
  have hYs : ContDiffAt ℝ ∞ Y x := hY ▸ (inputUnits ε).contDiff.contDiffAt.comp x hz
  have hgrad (γ : Word) : U (jet γ (gradient z) x) = jet γ (gradient Y) x := by
    funext i
    change inputUnits ε (jet γ (gradient z) x i) = jet γ (gradient Y) x i
    rw [jet_gradient hz,jet_gradient hYs,← jet_cons i γ z,← jet_cons i γ Y,← hY]
    exact (jet_linear hz (inputUnits ε) _).symm
  rw [row_remaining_eq A z x α a hz,row_remaining_eq B Y x α b hYs,map_sub,map_sub,ha]
  apply congrArg (fun v : State => R b - v)
  unfold terms
  rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply,hj,hgrad]

theorem sideProjection_native (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ε : ℝ) (he : 0 < ε) (heq : q.e = e.scaled ε)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hclock : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧ D db g y = 0 ∧ g y ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) (i : Axis) :
    let p := affineClock t d₀ g x
    let zN := LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g
    let θ : Point → InterceptParam := fun y => (zN y,g y,lowerClockSlope t g y)
    let Y := fun y => ε • zN y
    let W := entranceWordColumn q t d₀ g α
    let b := (symbols e).coeff (zN x)
    (c q p).ehat (lowerNativeRows (c q p) (Graph.diff W p)) i =
      sideProjection b i (normalizedSource e zN g (lowerClockSlope t g) x α ε -
        remainingTime α (tiltedCoeff e ∘ θ) Y x) := by
  intro p zN θ Y W b
  let z := state q ∘ affineClock t d₀ g
  let A := entrancePressureOperator q t d₀ g
  let B := tiltedCoeff e ∘ θ
  let L := sideProjection (scaleCoeff ε b) i
  let R := sideProjection b i
  have hgn := hclock.self_of_nhds.2.2.2
  have hn : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hθ : ContDiffAt ℝ ∞ θ x := hn.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
  have hA := entrance_pressure_operator_smooth q t d₀ g x h hz hg hgn ha
  have hB := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hu (y : Point) : scaleQ ε (zN y) = z y := by
    change scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hY : inputUnits ε ∘ z = Y := by
    funext y
    change inputUnits ε (z y) = ε • LowerMatrix.normalized ε (z y)
    rcases z y with ⟨v,k,w⟩
    simp [inputUnits_apply,LowerMatrix.normalized,smul_smul,he.ne']
  have hAB : ∀ᶠ y in 𝓝 x, ∀ ξ : Grad Q, L (A y ξ) = R (B y (gradientUnits ε ξ)) := by
    filter_upwards [hr] with y hy' ξ
    have hh := sideProjection_units b i e (θ y) ε he.ne' hy' ξ
    change L ((operator (e.scaled ε) (scaleQ ε (zN y))).comp
      (physicalTiltedArrayCLM (θ y).2.1 (θ y).2.2) ξ) = _ at hh
    rw [hu y,← heq] at hh
    exact hh
  let M := (ε*ε) • R
  have hF : (fun y => L ((forcing q.e ∘ z) y)) =ᶠ[𝓝 x]
      (fun y => M ((forcing e ∘ zN) y)) := by
    filter_upwards [hr] with y hy'
    have hh := sideProjection_forcing b i e (zN y) ε he.ne' hy'
    rw [hu y,← heq] at hh
    exact hh
  have hj := (jet_congr hF α).self_of_nhds
  rw [jet_linear ((forcing_smooth h.regular).comp x hz) L α,
    jet_linear ((forcing_smooth hr.self_of_nhds).comp x hn) M α] at hj
  have hc : c q p = scaleCoeff ε b := SmallDensity.chart_coeff he.ne' heq hr.self_of_nhds
  have hp := physical_source_eq q t d₀ g x α ht hb hy hclock hv hi h hz hg ha hL
  have htest (r : PressureEnergy.Errors) : (c q p).ehat r i = L (assemble r) := by
    rw [hc,show L = sideProjection (scaleCoeff ε b) i from rfl,sideProjection_apply,
      extract_assemble]
  rw [htest,hp]
  apply projected_linear A B z Y x α ε L R _ _ hA hB hz hY hAB
  rw [map_smul]
  exact hj

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
