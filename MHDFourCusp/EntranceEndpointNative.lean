import MHDFourCusp.EntranceFineSourceSplit

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open scoped ContDiff

theorem entrance_native_gradient_exact
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hv : q.Valid (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let a := fun i : Axis => t x * D (dy i) g x
    physicalTiltedArrayCLM (g x) a (gradient (state q ∘ F) x) =
      gradient (state q) (F x) := by
  intro F a
  let p := F x
  let u := state q ∘ F
  let ξ := gradient u x
  have hsteps (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    (state q) u ht hb (hy i) hg h0 hgb hn (state_diff hv) (Filter.EventuallyEq.rfl)
  have ht' : gradient (state q) p none = (g x)⁻¹ • ξ none := (hsteps 0).1
  have hb' : gradient (state q) p normalIndex = ξ normalIndex := (hsteps 0).2.1
  have hi' (i : Axis) : gradient (state q) p (sideIndex i) = ξ (sideIndex i) -
      (a i / g x) • ξ none := (hsteps i).2.2
  rw [physicalTiltedArrayCLM_apply]
  symm
  funext j
  cases j with
  | none =>
    simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,Fin.sum_univ_two] using ht'
  | some j =>
    fin_cases j
    · simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,normalIndex,Fin.sum_univ_two] using hb'
    · simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,Fin.sum_univ_two,
        smul_neg,sub_eq_add_neg,smul_smul,div_eq_mul_inv,mul_comm] using hi' 0
    · simpa [physicalTiltedArray,spatialMask,timeMask,sideMask,sideIndex,Fin.sum_univ_two,
        smul_neg,sub_eq_add_neg,smul_smul,div_eq_mul_inv,mul_comm] using hi' 1

/-- The top endpoint has the native pressure linearization at the
actual physical gradient, plus a sum in which at least one word
letter hits the affine clock. The undifferentiated clock is not
included in the latter sum. -/
theorem entrance_endpoint_native
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ ∞ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let O := operator q.e ∘ z
    let ξ := gradient z x
    let b := fun y => physicalTiltedArrayCLM (g y) (fun i => t y * D (dy i) g y) ξ
    let E := fun w => forcing q.e w - operator q.e w (gradient (state q) p)
    jet α (forcing q.e ∘ z) x - jet α (entrancePressureOperator q t d₀ g) x ξ =
      jet α (E ∘ z) x - interior 0 α O b x := by
  intro F p z O ξ b E
  have hP := entrance_pressure_operator_smooth q t d₀ g x h hq hg hn ha
  have hO := (op_smooth h.regular).comp x hq
  have hF := (forcing_smooth h.regular).comp x hq
  have hb' : ContDiffAt ℝ ∞ b x := by
    unfold b physicalTiltedArrayCLM
    have hclm : ContDiffAt ℝ ∞ (fun y => physicalTiltedArrayCLM (g y)
        (fun i => t y * D (dy i) g y)) x := by
      unfold physicalTiltedArrayCLM
      exact contDiffAt_const.add ((hg.inv hn).smul (contDiffAt_const.sub
        (ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const)))
    exact hclm.clm_apply contDiffAt_const
  have hξ : b x = gradient (state q) p :=
    entrance_native_gradient_exact q t d₀ g x ht hb hy (hg.differentiableAt (by simp))
      h0 hgb hn h.valid
  have he : jet α (entrancePressureOperator q t d₀ g) x ξ =
      jet α (fun y => O y (b y)) x := by
    symm
    exact jet_linear hP (ContinuousLinearMap.apply ℝ Rows ξ) α
  have hh : jet α (fun y => O y (gradient (state q) p)) x =
      jet α O x (gradient (state q) p) :=
    jet_linear hO (ContinuousLinearMap.apply ℝ Rows (gradient (state q) p)) α
  have hE : jet α (E ∘ z) x = jet α (forcing q.e ∘ z) x -
      jet α (fun y => O y (gradient (state q) p)) x := by
    let G := fun y => O y (gradient (state q) p)
    have hG : ContDiffAt ℝ ∞ G x := hO.clm_apply contDiffAt_const
    have hn := jet_linear hG (-(ContinuousLinearMap.id ℝ Rows)) α
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply] at hn
    change jet α (fun y => (forcing q.e ∘ z) y - G y) x = _
    simp only [sub_eq_add_neg]
    rw [jet_add hF hG.neg,hn]
  rw [he,leibniz hO hb',endpoint (Nat.zero_le _),hξ,hE,hh]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_endpoint_native
