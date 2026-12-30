import MHDFourCusp.EntranceOperator

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

theorem entrance_forcing_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hv : q.Valid (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    entrancePressureOperator q t d₀ g x (gradient (state q ∘ F) x) =
      forcing q.e (state q (F x)) := by
  let F := affineClock t d₀ g
  let p := F x
  let u := state q ∘ F
  let a := fun i : Fin 2 => t x * D (dy i) g x
  let ξ := gradient u x
  have hsteps (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    (state q) u ht hb (hy i) hg h0 hgb hn (state_diff hv) (Filter.EventuallyEq.rfl)
  have ht' : gradient (state q) p none = (g x)⁻¹ • ξ none := (hsteps 0).1
  have hb' : gradient (state q) p normalIndex = ξ normalIndex := (hsteps 0).2.1
  have hi' (i : Axis) : gradient (state q) p (sideIndex i) = ξ (sideIndex i) -
      (a i / g x) • ξ none := (hsteps i).2.2
  have hξ : gradient (state q) p = physicalTiltedArray (g x) a ξ := by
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
  change operator q.e (state q p) (physicalTiltedArrayCLM (g x) a ξ) =
    forcing q.e (state q p)
  rw [physicalTiltedArrayCLM_apply, ← hξ]
  exact equation hv

theorem entrance_forcing_germ
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z)) :
    let u := state q ∘ affineClock t d₀ g
    (fun z => entrancePressureOperator q t d₀ g z (gradient u z)) =ᶠ[𝓝 x]
      forcing q.e ∘ u := by
  filter_upwards [hg,hv] with z hgz hvz
  exact entrance_forcing_at q t d₀ g z ht hb hy hgz.1 hgz.2.1 hgz.2.2.1 hgz.2.2.2 hvz


/-- Smoothness is in the norm of the actual pulled continuous-linear operator. -/
theorem entrance_pressure_operator_smooth
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x) :
    ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x := by
  have hop := (op_smooth h.regular).comp x hq
  apply hop.clm_comp
  unfold physicalTiltedArrayCLM
  change ContDiffAt ℝ ∞ (fun z => _ + _ • (_ - ∑ i : Axis, _)) x
  exact contDiffAt_const.add ((hg.inv hn).smul (contDiffAt_const.sub
    (ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const)))


theorem entrance_commuted_rows_actual
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hgv : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hα : 2 ≤ α.length) :
    let F := affineClock t d₀ g
    let p := F x
    let u := state q ∘ F
    let H := Top.entranceWordColumn q t d₀ g α
    let P := entrancePressureOperator q t d₀ g
    let X := PressureEnergy.Graph.diff H p
    StripNorm.rowError (Top.c q p) X =
      extract (jet α (forcing q.e ∘ u) x - jet α P x (gradient u x) -
        α.count none • step none P x (Pi.single none (jet α u x)) -
        clockOther α P u x - interior 2 α P (gradient u) x) := by
  obtain ⟨hd,h0,hgb,hn⟩ := hg.self_of_nhds
  exact entrance_commuted_rows q t d₀ g x α ht hb hy hd h0 hgb hInv hL hq
    (entrance_pressure_operator_smooth q t d₀ g x h hq hgv hn ha)
    (entrance_forcing_germ q t d₀ g x ht hb hy hg hv) hα

end MHDFourCusp.MHD.PressureWord.Recovery.Product

