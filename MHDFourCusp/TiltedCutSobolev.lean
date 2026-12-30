import MHDFourCusp.TiltedRegularFeedback
import MHDFourCusp.TiltedPulledDensity
import MHDFourCusp.TiltedCurlScaled
import RayEmbedding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set MeasureTheory Filter Topology
open PressureEnergy (Box event vec Space)
open Recovery.Product (pulledStateJet)
open scoped ContDiff

/-- A smooth germ on a neighborhood of a compact set can be used
in the global Sobolev theorem without imposing global chart regularity. -/
theorem extend_smooth_near_compact (f : Point → Q) {K U : Set Point}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ f₁ : Point → Q, ContDiff ℝ ∞ f₁ ∧ ∀ z ∈ K, f₁ =ᶠ[𝓝 z] f := by
  obtain ⟨φ,hφ,hφs,hφv⟩ := hU.exists_smooth_support_eq
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne hφs.continuous.continuousOn
  have hpp : 0 < φ p := lt_of_le_of_ne (hφv ⟨p,rfl⟩).1 (by
    have he : p ∈ Function.support φ := hφ ▸ hKU hp
    exact (Function.mem_support.mp he).symm)
  let c := φ p / 3
  have hc : 0 < c := div_pos hpp (by norm_num)
  let χ := fun x => Real.smoothTransition (φ x/c-1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hφs.div_const c).sub contDiff_const)
  let f₁ := fun x => χ x • f x
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hzero : φ x = 0 := by
        by_contra hno
        exact hx (hφ ▸ (Function.mem_support.mpr hno))
      have hlt : φ x < c := hzero ▸ hc
      apply (contDiffAt_const (c := (0 : Q))).congr_of_eventuallyEq
      filter_upwards [hφs.continuous.continuousAt.eventually
        (gt_mem_nhds hlt)] with y hy
      have hy' : φ y/c - 1 ≤ 0 :=
        sub_nonpos.mpr ((div_le_iff₀ hc).mpr (by simpa using hy.le))
      simp [f₁,χ,Real.smoothTransition.zero_of_nonpos hy']
  refine ⟨f₁,hf₁,?_⟩
  intro x hx
  have hminx := isMinOn_iff.mp hmin x hx
  have hlt : 2*c < φ x := by dsimp [c]; linarith only [hpp,hminx]
  filter_upwards [hφs.continuous.continuousAt.eventually
    (lt_mem_nhds hlt)] with y hy
  have hy' : 1 ≤ φ y/c - 1 := by
    have hdiv : 2 ≤ φ y / c := (le_div_iff₀ hc).mpr hy.le
    linarith only [hdiv]
  simp [f₁,χ,Real.smoothTransition.one_of_one_le hy']

/-- Embedding on the fixed label cut. The factor on the left is the
constant minimum on that cut, not the variable spacing. No derivative
of a square root of the spacing is used. The estimate holds at a
representative seam as well as in the interior. -/
theorem cut_minimum_weighted_sobolev (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s m B : ℝ) (J : Cell b → ℝ) (f : Point → Q),
      0 ≤ m → (∀ z : Cell b, m ≤ J z) → ContDiff ℝ ∞ f →
      (∀ α : Word, α.length ≤ 2 → none ∉ α →
        Integrable (fun z : Cell b => J z * ‖jet α f (event s z)‖^2)
          (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, J z * ‖jet α f (event s z)‖^2
          ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ B) →
      ∀ z : Cell b, Real.sqrt m * ‖f (event s z)‖ ≤ C * Real.sqrt B := by
  have hside : ∀ i, b.lo i < b.hi i := Fin.cases hwidth b.period
  obtain ⟨C,hC,hEmbed⟩ := Cusp.Cell.cell_embedding (F := Q) (n := 2) hside
    (Cartesian.spatial 2) Cartesian.e none some (fun _ => Option.some_ne_none _)
    (fun i => Cartesian.spatial_single i) 3 le_rfl
  let A := Cusp.Cell.spatialWords (none : Index) (Weights.sob 3)
  let μ := Cusp.Cell.cellVolume b.lo b.hi
  refine ⟨C * A.card, by positivity,?_⟩
  intro s m B J f hm hJ hf hB z
  have hstep (α : Word) (ha : α ∈ A) :
      Real.sqrt m * Exchange.size μ 1 (fun y : Cell b => jet α f (event s y)) ≤
        Real.sqrt B := by
    obtain ⟨hlen,hnot⟩ := Cusp.Cell.mem_spatialWords.mp ha
    have hlen' : α.length ≤ 2 := hlen
    obtain ⟨hInt,hvol⟩ := hB α hlen' hnot
    have hplain : Continuous (fun y : Cell b => ‖jet α f (event s y)‖^2) :=
      (((Composition.smooth Cartesian.e α hf).continuous.comp
        (Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val))).norm).pow 2
    have hint : Integrable (fun y : Cell b => ‖jet α f (event s y)‖^2) μ :=
      hplain.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcmp := integral_mono (hint.const_mul m) hInt
      (fun y => mul_le_mul_of_nonneg_right (hJ y) (sq_nonneg _))
    change Real.sqrt m *
      Real.sqrt (∫ y : Cell b, (1 : Cell b → ℝ) y * ‖jet α f (event s y)‖^2 ∂μ) ≤ _
    simp only [Pi.one_apply,one_mul]
    rw [← Real.sqrt_mul hm, ← integral_const_mul]
    exact Real.sqrt_le_sqrt (hcmp.trans hvol)
  have hpt := hEmbed (s • vec .t) f hf z
  change ‖f (event s z)‖ ≤ C * ∑ α ∈ A,
    Exchange.size μ 1 (fun y : Cell b => jet α f (event s y)) at hpt
  calc
    _ ≤ Real.sqrt m * (C * ∑ α ∈ A,
        Exchange.size μ 1 (fun y : Cell b => jet α f (event s y))) :=
      mul_le_mul_of_nonneg_left hpt (Real.sqrt_nonneg _)
    _ = C * ∑ α ∈ A, Real.sqrt m *
        Exchange.size μ 1 (fun y : Cell b => jet α f (event s y)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ C * (A.card * Real.sqrt B) := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum hstep).trans_eq (by simp)) hC
    _ = _ := by ring

/-- Apply the fixed-cut estimate to a normal letter of the actual
pulled pressure state. Only the first three spatial derivatives
in its (J)-weighted density are needed. -/
theorem cut_weighted_normal_jet (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : PressureRows.Chart) (F : Point → Point) (s m B : ℝ),
      0 ≤ m → (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      ContDiff ℝ ∞ (state q ∘ F) →
      (∀ α : Word, α.length ≤ 2 → none ∉ α →
        Integrable (fun z : Cell b => q.J (F (event s z)) *
          ‖pulledStateJet q F (normalIndex::α) (event s z)‖^2)
          (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, q.J (F (event s z)) *
          ‖pulledStateJet q F (normalIndex::α) (event s z)‖^2
          ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ B) →
      ∀ z : Cell b, Real.sqrt m * ‖pulledStateJet q F [normalIndex] (event s z)‖ ≤
        C * Real.sqrt B := by
  obtain ⟨C,hC,h⟩ := cut_minimum_weighted_sobolev b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m B hm hJ hs hB
  apply h s m B (fun z => q.J (F (event s z))) _ hm hJ (contDiff_iff_contDiffAt.mpr fun _ => step_smooth hs.contDiffAt normalIndex)
  intro α hlen hnt
  simpa only [pulledStateJet, jet_cons] using hB α hlen hnt

/-- Local-on-a-neighborhood version for the actual pulled chart.
The extension agrees to every derivative on the cut. -/
theorem cut_weighted_normal_jet_on (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : PressureRows.Chart) (F : Point → Point) (s m B : ℝ) (U : Set Point),
      0 ≤ m → (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      (∀ α : Word, α.length ≤ 2 → none ∉ α →
        Integrable (fun z : Cell b => q.J (F (event s z)) *
          ‖pulledStateJet q F (normalIndex::α) (event s z)‖^2)
          (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, q.J (F (event s z)) *
          ‖pulledStateJet q F (normalIndex::α) (event s z)‖^2
          ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ B) →
      ∀ z : Cell b, Real.sqrt m * ‖pulledStateJet q F [normalIndex] (event s z)‖ ≤
        C * Real.sqrt B := by
  obtain ⟨C,hC,h⟩ := cut_minimum_weighted_sobolev b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m B U hm hJ hU hcut hs hB z
  let L := fun z : Cell b => event s z
  have hL : Continuous L :=
    Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  let z₀ : Cell b := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
  obtain ⟨f,hf,hEq⟩ := extend_smooth_near_compact (state q ∘ F)
    (isCompact_range hL) ⟨L z₀,⟨z₀,rfl⟩⟩ hU (by rintro _ ⟨y,rfl⟩; exact hcut y) hs
  have hgre (α : Word) (y : Cell b) :
      jet α (step normalIndex f) (event s y) =
        pulledStateJet q F (normalIndex::α) (event s y) := by
    rw [← jet_cons]
    exact (jet_congr (hEq (L y) ⟨y,rfl⟩) (normalIndex::α)).self_of_nhds
  rw [← hgre [] z]
  exact h s m B (fun y => q.J (F (event s y))) (step normalIndex f) hm hJ
    (contDiff_iff_contDiffAt.mpr fun _ => step_smooth hf.contDiffAt normalIndex)
    (by intro α ha hb; simpa only [hgre α] using hB α ha hb) z

/-- Local-on-a-neighborhood version for the actual pulled chart.
Take the projection to the residual state before embedding so the
state estimate need not pay for undoing the geometric rescaling. -/
theorem cut_weighted_normal_projection_on (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : PressureRows.Chart) (F : Point → Point) (s m B : ℝ) (U : Set Point) (P : Q →L[ℝ] Q),
      0 ≤ m → (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      (∀ α : Word, α.length ≤ 2 → none ∉ α →
        Integrable (fun z : Cell b => q.J (F (event s z)) *
          ‖P (pulledStateJet q F (normalIndex::α) (event s z))‖^2)
          (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, q.J (F (event s z)) *
          ‖P (pulledStateJet q F (normalIndex::α) (event s z))‖^2
          ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ B) →
      ∀ z : Cell b, Real.sqrt m * ‖P (pulledStateJet q F [normalIndex] (event s z))‖ ≤
        C * Real.sqrt B := by
  obtain ⟨C,hC,h⟩ := cut_minimum_weighted_sobolev b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m B U P hm hJ hU hcut hs hB z
  let L := fun z : Cell b => event s z
  have hL : Continuous L :=
    Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  let z₀ : Cell b := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
  obtain ⟨f,hf,hEq⟩ := extend_smooth_near_compact (state q ∘ F)
    (isCompact_range hL) ⟨L z₀,⟨z₀,rfl⟩⟩ hU (by rintro _ ⟨y,rfl⟩; exact hcut y) hs
  let fP := P ∘ f
  have hfP : ContDiff ℝ ∞ fP := P.contDiff.comp hf
  have hgre (α : Word) (y : Cell b) :
      jet α (step normalIndex fP) (event s y) =
        P (pulledStateJet q F (normalIndex::α) (event s y)) := by
    rw [← jet_cons]
    change jet (normalIndex::α) (fun p => P (f p)) (event s y) = _
    rw [jet_linear hf.contDiffAt P]
    exact congrArg P ((jet_congr (hEq (L y) ⟨y,rfl⟩) (normalIndex::α)).self_of_nhds)
  rw [← hgre [] z]
  exact h s m B (fun y => q.J (F (event s y))) (step normalIndex fP) hm hJ
    (contDiff_iff_contDiffAt.mpr fun _ => step_smooth hfP.contDiffAt normalIndex)
    (by intro α ha hb; simpa only [hgre α] using hB α ha hb) z

/-- At low order the spatial Sobolev inputs are paid directly by
the amplitude-scaled density. Project first: the residual component
is unchanged by the amplitude scaling of the geometry. -/
theorem cut_residual_jet_density
    (q : PressureRows.Chart) (F : Point → Point) (x : Point) (ε m : ℝ)
    (α : Word) (N : ℕ) (hm : 0 < m)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hlen : 0 < α.length) (h3 : α.length ≤ 3) (hN : α.length ≤ N) :
    q.J (F x) * ‖Frame.πH (Fin 2) State (pulledStateJet q F α x)‖^2 ≤
      Recovery.Product.pulledScaledDensity q F ε N m x := by
  let w := pulledStateJet q F α x
  let u := SmallDensity.scaled ε w
  let d := Recovery.Product.pulledScaledDensity q F ε N m x
  have hpow : Recovery.Product.power α = 0 := by
    rw [Recovery.Product.power_eq,max_eq_left]
    have hl : (α.length : ℝ) ≤ 3 := by exact_mod_cast h3
    linarith only [Recovery.Product.degree_hi α,hl]
  have hNw : ‖Frame.πH (Fin 2) State w‖ ≤ ‖u‖ := by
    rw [Frame.πH_apply]
    have he : u.2.2 = w.2.2 := rfl
    change ‖((0 : State),(0 : Normal.Geometry (Fin 2)),w.2.2)‖ ≤ ‖u‖
    rw [Prod.norm_def,Prod.norm_def ((0 : Normal.Geometry (Fin 2)),w.2.2),
      norm_zero,norm_zero,max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _),← he]
    exact (norm_snd_le u.2).trans (norm_snd_le u)
  have hz := (Recovery.Product.pulled_scaled_geometry_and_state q F ε x
    hm hJ hJ1 hlen hN).2
  rw [hpow,Real.rpow_zero,one_mul] at hz
  have hpoint := (mul_le_mul_of_nonneg_left hNw (Real.sqrt_nonneg _)).trans hz
  have hd : 0 ≤ d := Finset.sum_nonneg fun β _ =>
    mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ))
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hpoint 2
  change (Real.sqrt (q.J (F x)) * ‖Frame.πH (Fin 2) State w‖)^2 ≤
    (Real.sqrt d)^2 at hs
  rwa [mul_pow, Real.sq_sqrt hJ,Real.sq_sqrt hd] at hs

/-- On each actual tilted cut, the weak pointwise bound on the
normal residual derivative is supplied by the same integrated scaled
density as the energy estimate. It requires a single half-power of
the minimum, and no inverse amplitude factor. -/
theorem cut_residual_normal_from_scaled_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : PressureRows.Chart) (F : Point → Point) (s m ε : ℝ) (N : ℕ)
        (U : Set Point),
      0 < m → 3 ≤ N → (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      (∀ z : Cell b, q.J (F (event s z)) ≤ 1) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      Integrable (fun z : Cell b =>
        Recovery.Product.pulledScaledDensity q F ε N m (event s z))
        (Cusp.Cell.cellVolume b.lo b.hi) →
      ∀ z : Cell b, Real.sqrt m *
        ‖Frame.πH (Fin 2) State (pulledStateJet q F [normalIndex] (event s z))‖ ≤
        C * Real.sqrt (∫ y : Cell b,
          Recovery.Product.pulledScaledDensity q F ε N m (event s y)
          ∂Cusp.Cell.cellVolume b.lo b.hi) := by
  obtain ⟨C,hC,h⟩ := cut_weighted_normal_projection_on b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m ε N U hm hN hmin hJ1 hU hcut hs hInt
  apply h q F s m _ U (Frame.πH (Fin 2) State) hm.le hmin hU hcut hs
  intro α ha _
  let L := fun z : Cell b => event s z
  have hL : Continuous L := Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  have hG (y : Cell b) : ContDiffAt ℝ ∞ (state q ∘ F) (L y) :=
    hs.contDiffAt (hU.mem_nhds (hcut y))
  have hJ : Continuous (fun y : Cell b => q.J (F (event s y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hG y).snd.fst.fst.continuousAt.comp (f := L) hL.continuousAt
  have hjets : Continuous (fun y : Cell b =>
      Frame.πH (Fin 2) State (pulledStateJet q F (normalIndex::α) (event s y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (Frame.πH (Fin 2) State).continuous.continuousAt.comp
      ((jet_smooth (hG y) (normalIndex::α)).continuousAt.comp (f := L) hL.continuousAt)
  have hi : Integrable (fun y : Cell b => q.J (F (event s y)) *
      ‖Frame.πH (Fin 2) State (pulledStateJet q F (normalIndex::α) (event s y))‖^2)
      (Cusp.Cell.cellVolume b.lo b.hi) :=
    (hJ.mul (hjets.norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, integral_mono hi hInt ?_⟩
  intro y
  exact cut_residual_jet_density q F (event s y) ε m (normalIndex::α) N hm
    (hm.le.trans (hmin y)) (hJ1 y) (by simp) (by simp; omega) (by simp; omega)

open PressureRows (Chart D HasD Axis db dy)
open Divergence (dt)

/-- The weak norm above is a norm of the two physical residual
derivatives in the projected source. No inverse lapse is needed
in the longitudinal direction. -/
theorem affine_normal_residual_eq
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hs : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    Frame.πH (Fin 2) State (pulledStateJet q F [normalIndex] x) =
      (0,0,(D db q.V (F x),fun i => D db (q.W i) (F x))) := by
  let F := affineClock t d₀ g
  let p := F x
  have hK : HasD p db (fun y i => q.K i y) (fun i => D db (q.K i) p) :=
    HasD.pi fun i => hs.valid.K_D db i
  have hw (i : Axis) : DifferentiableAt ℝ (q.W i) p := (hs.valid.W_D db i).diff
  have hW : HasD p db (fun y i => q.W i y) (fun i => D db (q.W i) p) := by
    refine ⟨differentiableAt_pi.mpr hw,?_⟩
    rw [D,fderiv_pi hw]
    rfl
  have hpack : HasD p db (state q) (pack (q.jet db p)) :=
    (hs.valid.U_D' db).prod (((hs.valid.J_D db).prod hK).prod
      ((hs.valid.V_D db).prod hW))
  have hpull := (PressureRows.entrance_clock_native_gradient
    t dt db (dy 0) d₀ g x (state q) (state q ∘ F) ht hb (hy 0)
    hg h0 hgb hn hpack.diff Filter.EventuallyEq.rfl).2.1
  change Frame.πH (Fin 2) State (D db (state q ∘ F) x) = _
  change D db (state q) p = D db (state q ∘ F) x at hpull
  rw [← hpull, hpack.value]
  rfl

end MHDFourCusp.MHD.PressureWord.Top
