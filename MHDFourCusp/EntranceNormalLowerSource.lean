import MHDFourCusp.EntranceNormalSourceUnits

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

theorem gradient_inputUnits (ε : ℝ) {z : Point → Q} {x : Point}
    (hz : DifferentiableAt ℝ z x) :
    gradient (inputUnits ε ∘ z) x = gradientUnits ε (gradient z x) := by
  funext i
  change fderiv ℝ (inputUnits ε ∘ z) x (Cartesian.e i) = _
  rw [( (inputUnits ε).hasFDerivAt.comp x hz.hasFDerivAt).fderiv]
  rfl

/-- Project the actual lower source to the two rows used by normal
recovery. The order |β|+1 part is the actual recovered principal
input. The remaining pressure terms all have a coefficient hit. -/
theorem entrance_normal_lower_source_exact
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (β : Word) (ε : ℝ) (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧
      D db g y = 0 ∧ g y ≠ 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g β (state q)) (affineClock t d₀ g x))
    (hgv : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let X := PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g β) p
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let Θ : Point → InterceptParam := fun y => (zN y,g y,a y)
    let P := fun y => normalSourceRows.comp (tiltedCoeff e (Θ y))
    let W := inputUnits ε ∘ z
    let E := StripNorm.rowError (Top.c q p) X
    (E.v,E.compat) =
      (ε*ε) • jet β (fun y => normalSourceRows (forcing e (zN y))) x -
        terms 1 β P (gradient W) x := by
  intro F p z zN X a Θ P W E
  obtain ⟨hd,h0,hdb,hn⟩ := hg.self_of_nhds
  have hzn := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hΘ : ContDiffAt ℝ ∞ Θ x := hzn.prodMk (hgv.prodMk (contDiffAt_pi.mpr ha))
  have hO := (tiltedCoeff_smooth e (Θ x) hr.self_of_nhds hn).comp x hΘ
  have hP : ContDiffAt ℝ ∞ P x := contDiffAt_const.clm_comp hO
  have hW : ContDiffAt ℝ ∞ W x := (inputUnits ε).contDiff.contDiffAt.comp x hz
  have hzDiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ z y := by
    have hz1 : ContDiffAt ℝ 1 z x := hz.of_le (by simp)
    have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 z y := hz1.eventually (by decide)
    exact h1.mono fun _ h => h.differentiableAt (by simp)
  have hforcing := entrance_forcing_germ q t d₀ g x ht hb hy hg hv
  have hgerm : (fun y => P y (gradient W y)) =ᶠ[𝓝 x]
      (fun y => (ε*ε) • normalSourceRows (forcing e (zN y))) := by
    filter_upwards [hr,hforcing,hzDiff] with y hry hFy hDy
    have hunit := entrance_normalSource_operator_units q e t d₀ g y ε he heq hry (gradient z y)
    change normalSourceRows (entrancePressureOperator q t d₀ g y (gradient z y)) =
      P y (gradientUnits ε (gradient z y)) at hunit
    rw [← gradient_inputUnits ε hDy, hFy] at hunit
    rw [← hunit]
    change normalSourceRows (forcing q.e (z y)) = _
    rw [heq]
    have hnz : SmallFrozen.scaleQ ε (zN y) = z y := by
      change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
      rcases z y with ⟨v,j,b⟩
      simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
    rw [← hnz]
    exact normalSource_forcing_units e (zN y) ε he hry
  have hF : ContDiffAt ℝ ∞ (forcing e ∘ zN) x :=
    (forcing_smooth hr.self_of_nhds).comp x hzn
  have hNormF : ContDiffAt ℝ ∞ (fun y => normalSourceRows (forcing e (zN y))) x :=
    normalSourceRows.contDiff.contDiffAt.comp x hF
  have hsplit := (jet_congr hgerm β).self_of_nhds
  rw [leibniz hP (gradient_smooth hW),separate] at hsplit
  let A := (ε*ε) • ContinuousLinearMap.id ℝ H
  change P x (jet β (gradient W) x) + terms 1 β P (gradient W) x =
    jet β (fun y => A (normalSourceRows (forcing e (zN y)))) x at hsplit
  rw [jet_linear hNormF A β] at hsplit
  have hraw := congrArg normalSourceRows
    (entrance_word_pressure_operator q t d₀ g x β ht hb hy hd h0 hdb hInv hL)
  rw [normalSourceRows_apply,extract_assemble,← physicalTiltedArrayCLM_apply] at hraw
  have hunit := entrance_normalSource_operator_units q e t d₀ g x ε he heq hr.self_of_nhds
    (gradient (jet β z) x)
  change (E.v,E.compat) = normalSourceRows
    (entrancePressureOperator q t d₀ g x (gradient (jet β z) x)) at hraw
  change normalSourceRows (entrancePressureOperator q t d₀ g x (gradient (jet β z) x)) =
    P x (gradientUnits ε (gradient (jet β z) x)) at hunit
  rw [← commute_gradient hz β] at hraw hunit
  have hgEq : gradientUnits ε (jet β (gradient z) x) = jet β (gradient W) x := by
    funext i
    rw [gradientUnits_apply,jet_gradient hz,jet_gradient hW]
    change inputUnits ε (jet (i::β) z x) = jet (i::β) W x
    exact (jet_linear hz (inputUnits ε) _).symm
  rw [hunit,hgEq] at hraw
  change (E.v,E.compat) = P x (jet β (gradient W) x) at hraw
  rw [hraw]
  change P x (jet β (gradient W) x) =
    A (jet β (fun y => normalSourceRows (forcing e (zN y))) x) - terms 1 β P (gradient W) x
  rw [← hsplit,add_sub_cancel_right]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_normal_lower_source_exact
