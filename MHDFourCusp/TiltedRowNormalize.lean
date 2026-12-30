import MHDFourCusp.TiltedRowTame
import MHDFourCusp.TiltedLowerSpatial
import MHDFourCusp.SmallFrozenForcing

/-!
# Exact units of the lower row

Take the first frozen output with the final matrix removed. The
resulting map sees only the transverse matrices C, so its value is
unchanged by the eigenvector normalization. Its fixed input map
commutes with the restricted singleton slots. Neither the test nor
the amplitude is differentiated.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open Recovery.Product
open scoped ContDiff

theorem pre_scaled (b : TimeCoeff) (ε : ℝ) (r : Rows) :
    lowerSpatialPre (SmallFrozen.scaleCoeff ε b) r = lowerSpatialPre b r := by
  rw [lowerSpatialPre_apply,lowerSpatialPre_apply]
  rfl

theorem pre_tilted_units (b : TimeCoeff) (e : Eigen) (p : InterceptParam)
    (ε : ℝ) (he : ε ≠ 0) (hr : (symbols e).RegularAt p.1) (ξ : Grad Q) :
    lowerSpatialPre b (tiltedCoeff (e.scaled ε) (physicalIntercept ε p) ξ) =
      lowerSpatialPre b (tiltedCoeff e p (gradientUnits ε ξ)) := by
  conv_lhs => rw [← pre_scaled b ε]
  have h := fine_tilted_coeff_scale e (omitFinalM b) p ε he hr
  exact congrArg Prod.fst (DFunLike.congr_fun h ξ)

theorem pre_forcing_units (b : TimeCoeff) (e : Eigen) (z : Q)
    (ε : ℝ) (he : ε ≠ 0) (hr : (symbols e).RegularAt z) :
    lowerSpatialPre b (forcing (e.scaled ε) (SmallFrozen.scaleQ ε z)) =
      (ε*ε) • lowerSpatialPre b (forcing e z) := by
  have hf := SmallFrozen.forcing_scale he hr
  let r := forcing (e.scaled ε) (SmallFrozen.scaleQ ε z)
  let s := forcing e z
  have hv : (extract r).v = (ε*ε) • (extract s).v := congrArg Prod.fst hf
  have hw : (extract r).compat = (ε*ε) • (extract s).compat := congrArg (fun w => w.2.1) hf
  change lowerSpatialPre b r = (ε*ε) • lowerSpatialPre b s
  rw [lowerSpatialPre_apply,lowerSpatialPre_apply,hv,hw]
  simp only [Pi.smul_apply,map_smul,← Finset.smul_sum,smul_add]

theorem row_source_linear (A B : Point → Grad Q →L[ℝ] Rows) (z Y : Point → Q)
    (x : Point) (α : Word) (ε : ℝ) (out : Rows →L[ℝ] State) (R S : Rows)
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
    (hz : ContDiffAt ℝ ∞ z x) (hY : inputUnits ε ∘ z = Y)
    (hAB : ∀ᶠ y in 𝓝 x, ∀ ξ : Grad Q, out (A y ξ) = out (B y (gradientUnits ε ξ)))
    (hRS : out R = out S) :
    out (rowSource α A z x R) = out (rowSource α B Y x S) := by
  let L := gradientUnits ε
  let ev := fun ξ : Grad Q => out.comp (ContinuousLinearMap.apply ℝ Rows ξ)
  have hj (β : Word) (ξ : Grad Q) :
      out (jet β A x ξ) = out (jet β B x (L ξ)) := by
    have h : (fun y => ev ξ (A y)) =ᶠ[𝓝 x] (fun y => ev (L ξ) (B y)) :=
      hAB.mono fun _ hy => hy ξ
    have hh := (jet_congr h β).self_of_nhds
    rw [jet_linear hA (ev ξ) β,jet_linear hB (ev (L ξ)) β] at hh
    exact hh
  have hYs : ContDiffAt ℝ ∞ Y x := hY ▸ (inputUnits ε).contDiff.contDiffAt.comp x hz
  have hgrad (γ : Word) : L (jet γ (gradient z) x) = jet γ (gradient Y) x := by
    funext i
    change inputUnits ε (jet γ (gradient z) x i) = jet γ (gradient Y) x i
    rw [jet_gradient hz,jet_gradient hYs,← jet_cons i γ z,← jet_cons i γ Y,← hY]
    exact (jet_linear hz (inputUnits ε) _).symm
  have hs (i : Index) (ξ : Grad Q) : L (rowSlots i ξ) = rowSlots i (L ξ) := by
    funext j
    simp only [L,rowSlots,gradientUnits_apply]
    split <;> simp
  have h₂ : out (terms 2 α A (gradient z) x) = out (terms 2 α B (gradient Y) x) := by
    unfold terms
    rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply,hj,hgrad]
  have h₁ : out (rowSingles α A z x) = out (rowSingles α B Y x) := by
    unfold rowSingles
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul,map_nsmul]
    have hi := hj [i] (rowSlots i (jet (α.erase i) (gradient z) x))
    rw [hs,hgrad] at hi
    exact congrArg (fun v : State => α.count i • v) hi
  simp only [rowSource,map_sub,hRS,h₁,h₂]

def physicalSource (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) : Rows :=
  let z := state q ∘ affineClock t d₀ g
  rowSource α (entrancePressureOperator q t d₀ g) z x (jet α (forcing q.e ∘ z) x)

/-- The physical and normalized expressions agree before M, with
the same frozen test in both statements. -/
theorem physical_source_units (b : TimeCoeff) (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ε : ℝ) (he : 0 < ε) (heq : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let zN := LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g
    lowerSpatialPre b (physicalSource q t d₀ g x α) =
      lowerSpatialPre b (normalizedSource e zN g (lowerClockSlope t g) x α ε) := by
  intro zN
  let z := state q ∘ affineClock t d₀ g
  let θ : Point → InterceptParam := fun y => (zN y,g y,lowerClockSlope t g y)
  let Y := fun y => ε • zN y
  let A := entrancePressureOperator q t d₀ g
  let B := tiltedCoeff e ∘ θ
  let out := lowerSpatialPre b
  have hn : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hθ : ContDiffAt ℝ ∞ θ x := hn.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
  have hA := entrance_pressure_operator_smooth q t d₀ g x h hz hg hgn ha
  have hB := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hu (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hY : inputUnits ε ∘ z = Y := by
    funext y
    change inputUnits ε (z y) = ε • LowerMatrix.normalized ε (z y)
    rcases z y with ⟨v,k,w⟩
    simp [inputUnits_apply,LowerMatrix.normalized,smul_smul,he.ne']
  have hAB : ∀ᶠ y in 𝓝 x, ∀ ξ : Grad Q, out (A y ξ) = out (B y (gradientUnits ε ξ)) := by
    filter_upwards [hr] with y hy ξ
    have hh := pre_tilted_units b e (θ y) ε he.ne' hy ξ
    change out ((operator (e.scaled ε) (SmallFrozen.scaleQ ε (zN y))).comp
      (physicalTiltedArrayCLM (θ y).2.1 (θ y).2.2) ξ) = _ at hh
    rw [hu y,← heq] at hh
    exact hh
  let M := (ε*ε) • out
  have hF : (fun y => out ((forcing q.e ∘ z) y)) =ᶠ[𝓝 x]
      (fun y => M ((forcing e ∘ zN) y)) := by
    filter_upwards [hr] with y hy
    have hh := pre_forcing_units b e (zN y) ε he.ne' hy
    rw [hu y,← heq] at hh
    exact hh
  have hj := (jet_congr hF α).self_of_nhds
  rw [jet_linear ((forcing_smooth h.regular).comp x hz) out α,
    jet_linear ((forcing_smooth hr.self_of_nhds).comp x hn) M α] at hj
  apply row_source_linear A B z Y x α ε out _ _ hA hB hz hY hAB
  rw [map_smul]
  exact hj

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.physical_source_units
