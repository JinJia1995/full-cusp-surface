import MHDFourCusp.TiltedLowerQ0Spacing
import MHDFourCusp.EntranceSpatialOffTime

/-! The ordinary lower q₀ singleton tests, with actual array slots retained. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

theorem entrance_singleton_normalized_test
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : Chart) (e : Eigen) (out un : Rows →L[ℝ] G)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (i : Index) (ξ : Grad Q) (ε : ℝ) (he : 0 < ε)
    (hGeom : ∀ v, out (scaleRows ε 1 v) = ε • un v)
    (hState : ∀ v, out (scaleRows 1 ε⁻¹ v) = un v)
    (heq : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let θ : Point → InterceptParam := fun y =>
      (LowerMatrix.normalized ε (z y),g y,fun i => t y * D (dy i) g y)
    let A := entrancePressureOperator q t d₀ g
    let B := tiltedCoeff e ∘ θ
    out (step i A x ξ) = un (step i B x (gradientUnits ε ξ)) := by
  intro F z θ A B
  let a := fun y (i : Axis) => t y * D (dy i) g y
  let L := gradientUnits ε
  have hθ : ContDiffAt ℝ ∞ θ x :=
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hq).prodMk
      (hg.prodMk (contDiffAt_pi.mpr ha))
  have hA := entrance_pressure_operator_smooth q t d₀ g x h hq hg hgn ha
  have hB := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hε (y : Point) : SmallFrozen.scaleQ ε (θ y).1 = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have heq₁ : (fun y => out.comp (A y)) =ᶠ[𝓝 x] (fun y => (un.comp (B y)).comp L) := by
    filter_upwards [hr] with y hy
    apply ContinuousLinearMap.ext
    intro ξ
    change out (operator q.e (z y) (physicalTiltedArrayCLM (g y) (fun i => a y i) ξ)) =
      un (operator e (θ y).1 (physicalTiltedArrayCLM (g y) (fun i => a y i) (L ξ)))
    let χ := physicalTiltedArrayCLM (g y) (fun i => a y i) ξ
    rw [heq, ← hε y]
    change out (operator (e.scaled ε) (SmallFrozen.scaleQ ε (θ y).1) χ) = _
    rw [central_covariance e (θ y).1 ε he.ne' hy, map_add, hGeom, hState,
      ← mask_units, gradientUnits_central]
    simp only [L,χ,centralInput,map_add,map_smul]
  let ev₁ := out.comp (ContinuousLinearMap.apply ℝ Rows ξ)
  let ev₂ := un.comp (ContinuousLinearMap.apply ℝ Rows (L ξ))
  have h₁ := ev₁.hasFDerivAt.comp x (hA.differentiableAt (by simp)).hasFDerivAt
  have h₂ := ev₂.hasFDerivAt.comp x (hB.differentiableAt (by simp)).hasFDerivAt
  have heval : (ev₁ ∘ A) =ᶠ[𝓝 x] (ev₂ ∘ B) :=
    heq₁.mono fun y hy => DFunLike.congr_fun hy ξ
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq heval)) (Cartesian.e i)

theorem ordinary_units_geometry (c : SmallFrozen.Coeff) (ε : ℝ) (r : Rows) :
    ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c) (scaleRows ε 1 r) =
      ε • ordinaryQ0CLM c r :=
  congrArg (fun y : TestBlock => y.1) (roughScale_geometry c ε r)

theorem ordinary_units_state (c : SmallFrozen.Coeff) (ε : ℝ) (he : ε ≠ 0) (r : Rows) :
    ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c) (scaleRows 1 ε⁻¹ r) =
      ordinaryQ0CLM c r :=
  congrArg (fun y : TestBlock => y.1) (roughScale_state c ε he r)

/-- The spatial input never pays for differentiating the clock. A normal
or transverse coefficient hit on this input uses the unclocked operator
and the exact same normalized geometry input as the full derivative. -/
theorem ordinary_unclocked_step (e : Eigen) (c : SmallFrozen.Coeff) (z : Point → Q)
    (x : Point) (ε : ℝ) (he : ε ≠ 0) (ξ : Grad Q) (i : Index)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y))
    (hz : ContDiffAt ℝ ∞ z x) :
    ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c)
      (step i (operator (e.scaled ε) ∘ SmallFrozen.scaleQ ε ∘ z) x ξ) =
        ordinaryQ0CLM c (step i (operator e ∘ z) x (centralInput ε ξ)) := by
  let L := (ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c)).comp (ContinuousLinearMap.apply ℝ Rows ξ)
  let R := (ordinaryQ0CLM c).comp (ContinuousLinearMap.apply ℝ Rows (centralInput ε ξ))
  have hnorm := ((op_smooth hr.self_of_nhds).comp x hz).differentiableAt (by simp)
  have hscale : ContDiffAt ℝ ∞ (SmallFrozen.scaleQ ε ∘ z) x :=
    hz.fst.prodMk (hz.snd.fst.prodMk (contDiffAt_const.smul hz.snd.snd))
  have hphys := ((op_smooth (SmallFrozen.regular_scale hr.self_of_nhds ε)).comp x hscale).differentiableAt (by simp)
  have hL := L.hasFDerivAt.comp x hphys.hasFDerivAt
  have hR := R.hasFDerivAt.comp x hnorm.hasFDerivAt
  have heq : (L ∘ operator (e.scaled ε) ∘ SmallFrozen.scaleQ ε ∘ z) =ᶠ[𝓝 x]
      (R ∘ operator e ∘ z) := by
    filter_upwards [hr] with y hy
    change ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c)
      (operator (e.scaled ε) (SmallFrozen.scaleQ ε (z y)) ξ) =
      ordinaryQ0CLM c (operator e (z y) (centralInput ε ξ))
    rw [central_covariance e (z y) ε he hy, map_add, ordinary_units_geometry, ordinary_units_state c ε he]
    simp only [centralInput, map_add, map_smul]
  have hh := DFunLike.congr_fun (hL.unique (hR.congr_of_eventuallyEq heq)) (Cartesian.e i)
  simpa only [L,R,ContinuousLinearMap.comp_apply] using hh

/-- An exact no-loss bound for a spatial slot replacement. -/
theorem ordinary_spatial_replacement {α : Word} {i j : Index}
    (hi : i ∈ α) (hj : j ≠ none) :
    power (j :: α.erase i) ≤ power α := by
  apply power_mono
  have hn : (j :: α.erase i).length = α.length := (Recovery.removed hi rfl).1
  have ht : (j :: α.erase i).count none ≤ α.count none := by
    rw [List.count_cons_of_ne hj]
    exact (List.erase_sublist ..).count_le none
  have hc : ((j :: α.erase i).count none : ℝ) ≤ α.count none := by exact_mod_cast ht
  unfold degree Weights.degree
  rw [hn]
  linarith only [hc]

/-- A masked singleton is measured by its surviving transformed
slots, not by the norm of an unprojected residual row. -/
theorem ordinary_singleton_input (q : Chart) (F : Point → Point) (x : Point)
    (ε m : ℝ) (N : ℕ) (α : Word) (i : Index) (ξ : Grad Q) (p : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hiα : i ∈ α) (hN : α.length ≤ N)
    (hξ : ∀ j, ξ j = 0 ∨ (ξ j = pulledStateJet q F (j :: α.erase i) x ∧
      power (j :: α.erase i) ≤ p)) :
    m ^ p * (Real.sqrt (q.J (F x)) * ‖centralInput ε ξ‖) ≤ pulledScaledSize q F ε N m x := by
  rw [← mul_assoc]
  refine weighted_pi _ (mul_nonneg (Real.rpow_nonneg hm.le _) (Real.sqrt_nonneg _)) ?_
  intro j
  rcases hξ j with hj | ⟨hj,hp⟩
  · simp [centralInput,geometryInput,residualInput,hj,pulledScaledSize,Real.sqrt_nonneg]
  · have hs : (j :: α.erase i).length ≤ N := (Recovery.removed hiα rfl).1.le.trans hN
    have hb := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ
      (α := j :: α.erase i) (by simp) hs).2
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (centralInput_norm ε he he₁ ξ j) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)).trans ?_
    rw [hj]
    exact weaken hm (hmin.trans hJ) hp
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hb


/-- The projected ordinary row is constant in the explicit spacing slot
when the original derivative array and the physical test are held fixed.
This applies to every clock mask, not just the distinguished time mask. -/
theorem ordinary_tilted_spacing_constant (e : Eigen) (p : InterceptParam) (ξ : Grad Q) (J : ℝ) :
    let c := (symbols e).coeff p.1
    ordinaryQ0CLM c (tiltedCoeff e (atSpacing p.1 J,p.2) ξ) =
      ordinaryQ0CLM c (tiltedCoeff e p ξ) := by
  intro c
  simp only [tiltedCoeff, ContinuousLinearMap.comp_apply, operator_apply,
    ordinaryQ0CLM_apply, extract_assemble, coeff_atSpacing]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (c.C i) (time_explicitJ_rough_zero c J _ i)

def ordinarySpacingDir : InterceptParam := ((0,(1,0),0),0,0)

def withoutExplicitSpacing (p : InterceptParam) : InterceptParam :=
  ((p.1.1,(0,p.1.2.1.2),p.1.2.2),p.2)

theorem ordinary_spacing_dir_split (p : InterceptParam) :
    p = withoutExplicitSpacing p + p.1.2.1.1 • ordinarySpacingDir := by
  rcases p with ⟨⟨u,⟨j,k⟩,w⟩,g,a⟩
  simp [withoutExplicitSpacing,ordinarySpacingDir,smul_eq_mul]

/-- Project before taking the directional norm: the actual spacing
direction is killed by the matched frozen ordinary test. -/
theorem ordinary_tilted_spacing_fderiv_zero (e : Eigen) (p : InterceptParam) (ξ : Grad Q)
    (hr : (symbols e).RegularAt p.1) (hg : p.2.1 ≠ 0) :
    ordinaryQ0CLM ((symbols e).coeff p.1)
        (fderiv ℝ (tiltedCoeff e) p ordinarySpacingDir ξ) = 0 := by
  let c := (symbols e).coeff p.1
  let ev := (ordinaryQ0CLM c).comp (ContinuousLinearMap.apply ℝ Rows ξ)
  let T := fun s : ℝ => p + s • ordinarySpacingDir
  have hT : HasDerivAt T ordinarySpacingDir 0 := by
    simpa only [T, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const ordinarySpacingDir).const_add p)
  have hT₀ : T 0 = p := by simp [T]
  have hb := ((tiltedCoeff_smooth e p hr hg).differentiableAt (by simp)).hasFDerivAt
  have hb' : HasFDerivAt (tiltedCoeff e) (fderiv ℝ (tiltedCoeff e) p) (T 0) := hT₀.symm ▸ hb
  have hb'' := hb'.comp_hasDerivAt 0 hT
  have h := ev.hasFDerivAt.comp_hasDerivAt 0 hb''
  have hconst (s : ℝ) :
      ev (tiltedCoeff e (T s)) = ev (tiltedCoeff e p) := by
    have hT' : T s = (atSpacing p.1 (p.1.2.1.1+s),p.2) := by
      rcases p with ⟨⟨u,⟨j,k⟩,w⟩,b,a⟩
      simp [T,atSpacing,ordinarySpacingDir,smul_eq_mul]
    rw [hT']
    exact ordinary_tilted_spacing_constant e p ξ _
  have hz := h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hconst s).symm)
  exact hz.unique (hasDerivAt_const 0 (ev (tiltedCoeff e p)))

/-- Uniform normalized derivative control after discarding the exact null
spacing direction. The ordinary projection remains fixed at the base point. -/
theorem ordinary_tilted_step_bound (e : Eigen) {K : Set InterceptParam}
    (hK : IsCompact K) (hr : ∀ p ∈ K, (symbols e).RegularAt p.1)
    (hg : ∀ p ∈ K, p.2.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : Point → InterceptParam) (x : Point) (i : Index) (ξ : Grad Q),
      θ x ∈ K → DifferentiableAt ℝ θ x →
      let out := ordinaryQ0CLM ((symbols e).coeff (θ x).1)
      ‖out (step i (tiltedCoeff e ∘ θ) x ξ)‖ ≤
        ‖out‖ * (C * ‖withoutExplicitSpacing (step i θ x)‖ * ‖ξ‖) := by
  let D := fun p : InterceptParam => fderiv ℝ (tiltedCoeff e) p
  have hD : ContinuousOn (fun p => ‖D p‖) K := by
    intro p hp
    have hd := (tiltedCoeff_smooth e p (hr p hp) (hg p hp)).fderiv_right (m := ∞) (by simp)
    exact hd.continuousAt.norm.continuousWithinAt
  obtain ⟨b,hb⟩ := (hK.image_of_continuousOn hD).bddAbove
  refine ⟨max 0 b,le_max_left _ _,?_⟩
  intro θ x i ξ hx hθ out
  let p := θ x
  let v := step i θ x
  let u := withoutExplicitSpacing v
  have hF := ((tiltedCoeff_smooth e p (hr _ hx) (hg _ hx)).differentiableAt (by simp)).hasFDerivAt
  have hh := (hF.comp x hθ.hasFDerivAt).fderiv
  have he : step i (tiltedCoeff e ∘ θ) x = D p v := by
    change fderiv ℝ (tiltedCoeff e ∘ θ) x (Cartesian.e i) = _
    rw [hh, ContinuousLinearMap.comp_apply]
    rfl
  have hn : out (D p v ξ) = out (D p u ξ) := by
    have hzero := ordinary_tilted_spacing_fderiv_zero e p ξ (hr _ hx) (hg _ hx)
    change out (D p ordinarySpacingDir ξ) = 0 at hzero
    conv_lhs => rw [ordinary_spacing_dir_split v]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      hzero, smul_zero, add_zero, u]
  have hB : ‖D p‖ ≤ max 0 b := (hb ⟨p,hx,rfl⟩).trans (le_max_right _ _)
  rw [he,hn]
  exact (out.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((D p u).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right
      (((D p).le_opNorm u).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _)))
    (norm_nonneg _))

/-- The original spatial mask uses only spatial replacements of a word
letter. No additional power of the minimum spacing is needed. -/
theorem ordinary_spatial_mask_slots (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (i : Index) (hi : i ∈ α)
    (hZ : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let ξ := spatialMask (jet (α.erase i) (gradient (state q ∘ F)) x)
    ∀ j, ξ j = 0 ∨ (ξ j = pulledStateJet q F (j :: α.erase i) x ∧
      power (j :: α.erase i) ≤ power α) := by
  intro ξ j
  by_cases hj : j = none
  · left
    simp [ξ, spatialMask, hj]
  · right
    exact ⟨by simp [ξ,spatialMask,hj,jet_gradient hZ,pulledStateJet,jet_cons],
      ordinary_spatial_replacement hi hj⟩

/-- Only the actual restored time input may increase the exponent. Its
bound uses the exponent of that exact word, including the clipping in power. -/
theorem ordinary_time_mask_slots (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (i : Index) (hZ : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let ξ := timeMask (jet (α.erase i) (gradient (state q ∘ F)) x)
    ∀ j, ξ j = 0 ∨ (ξ j = pulledStateJet q F (j :: α.erase i) x ∧
      power (j :: α.erase i) ≤ power (none :: α.erase i)) := by
  intro ξ j
  by_cases hj : j = none
  · subst j
    exact Or.inr ⟨by simp [ξ,timeMask,jet_gradient hZ,pulledStateJet,jet_cons], le_rfl⟩
  · exact Or.inl (by simp [ξ,timeMask,Pi.single_apply,hj])

theorem ordinary_central_time_mask (q : Chart) (F : Point → Point) (x : Point) (α : Word)
    (hα : none ∈ α) (hq : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    timeMask (jet (α.erase none) (gradient (state q ∘ F)) x) =
      Pi.single none (jet α (state q ∘ F) x) := by
  unfold timeMask
  rw [jet_gradient hq, restore hq hα]

theorem ordinary_central_time_power {α : Word} (ha : none ∈ α) :
    power (none :: α.erase none) = power α := by
  have hn : (none :: α.erase none).length = α.length := (Recovery.removed ha rfl).1
  have hc : (none :: α.erase none).count none = α.count none := by
    have hpos := List.count_pos_iff.mpr ha
    simp only [List.count_cons_self, List.count_erase_self]
    omega
  simp only [power_eq,degree,Weights.degree,hn,hc]

def ordinaryUnclockedParam (z : Q) : InterceptParam := (z,1,0)

theorem ordinary_unclocked_coeff (e : Eigen) (z : Q) :
    tiltedCoeff e (ordinaryUnclockedParam z) = operator e z := by
  apply ContinuousLinearMap.ext
  intro ξ
  change operator e z (physicalTiltedArrayCLM 1 0 ξ) = operator e z ξ
  rw [physicalTiltedArrayCLM_apply]
  congr 1
  funext i
  by_cases hi : i = none
  · subst i
    simp [physicalTiltedArray,spatialMask,timeMask]
  · simp [physicalTiltedArray,spatialMask,timeMask,Pi.single_apply,hi]

theorem ordinary_unclocked_param_step (z : Point → Q) (x : Point) (i : Index)
    (hz : DifferentiableAt ℝ z x) :
    step i (ordinaryUnclockedParam ∘ z) x = (step i z x,0,0) := by
  have h := hz.hasFDerivAt.prodMk (hasFDerivAt_const (c := ((1:ℝ),(0 : Fin 2 → ℝ))) (x := x))
  change HasFDerivAt (ordinaryUnclockedParam ∘ z) ((fderiv ℝ z x).prod 0) x at h
  change fderiv ℝ (ordinaryUnclockedParam ∘ z) x (Cartesian.e i) = _
  rw [h.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply] <;> rfl

/-- The unclocked spatial coefficient estimate uses only the normalized
physical state derivative, with its explicit spacing coordinate removed. -/
theorem ordinary_unclocked_step_bound (e : Eigen) {K : Set Q}
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Point → Q) (x : Point) (i : Index) (ξ : Grad Q),
      z x ∈ K → DifferentiableAt ℝ z x →
      let out := ordinaryQ0CLM ((symbols e).coeff (z x))
      ‖out (step i (operator e ∘ z) x ξ)‖ ≤
        ‖out‖ * (C * ‖withoutExplicitSpacing (step i z x,0,0)‖ * ‖ξ‖) := by
  let K' := ordinaryUnclockedParam '' K
  have hK' : IsCompact K' := hK.image (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hr' : ∀ y ∈ K', (symbols e).RegularAt y.1 := by
    rintro _ ⟨v,hv,rfl⟩
    exact hr v hv
  have hg' : ∀ y ∈ K', y.2.1 ≠ 0 := by
    rintro _ ⟨v,hv,rfl⟩
    exact one_ne_zero
  obtain ⟨C,hC,hbound⟩ := ordinary_tilted_step_bound e hK' hr' hg'
  refine ⟨C,hC,?_⟩
  intro z x i ξ hx hz out
  have hθ : DifferentiableAt ℝ (ordinaryUnclockedParam ∘ z) x :=
    hz.prodMk (differentiableAt_const (c := ((1:ℝ),(0 : Fin 2 → ℝ))))
  have he : tiltedCoeff e ∘ ordinaryUnclockedParam ∘ z = operator e ∘ z := by
    funext y
    exact ordinary_unclocked_coeff e (z y)
  have hh := hbound (ordinaryUnclockedParam ∘ z) x i ξ ⟨z x,hx,rfl⟩ hθ
  rw [he,ordinary_unclocked_param_step z x i hz] at hh
  exact hh

end MHDFourCusp.MHD.PressureWord.Recovery.Product

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open Recovery.Product
open scoped ContDiff

/-- The actual cut coefficient is normalized only at the fixed test point. -/
theorem ordinary_cut_coeff (q : Chart) (p : Point) (e : Eigen) (ε : ℝ)
    (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (hr : (symbols e).RegularAt (LowerMatrix.normalized ε (state q p))) :
    c q p = SmallFrozen.scaleCoeff ε ((symbols e).coeff (LowerMatrix.normalized ε (state q p))) := by
  have hz : SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (state q p)) = state q p := by
    rcases state q p with ⟨w,k,v⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  have hc := SmallFrozen.coeff_scale he hr
  change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (state q p))) = _ at hc
  rw [hz, ← heq] at hc
  exact hc

/-- One actual singleton input, tested in the physical row before estimating.
The compact coefficient derivative is fed the projected parameter velocity;
in particular this theorem never charges the explicit spacing derivative. -/
theorem entrance_ordinary_masked_singleton_paid
    (e : Eigen) {K : Set InterceptParam}
    (hK : IsCompact K) (hrK : ∀ p ∈ K, (symbols e).RegularAt p.1)
    (hgK : ∀ p ∈ K, p.2.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (i : Index) (ξ : Grad Q) (N : ℕ)
      (m ε p₀ G U : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let θ : Point → InterceptParam := fun y =>
      (LowerMatrix.normalized ε (z y),g y,fun k => t y * D (dy k) g y)
    0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    i ∈ α → α.length ≤ N → θ x ∈ K →
    PressureWord.Smooth q p → ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (θ y).1) →
    |g x| ≤ G → ‖withoutExplicitSpacing (step i θ x)‖ ≤ U →
    (∀ j, ξ j = 0 ∨ (ξ j = pulledStateJet q F (j :: α.erase i) x ∧
      power (j :: α.erase i) ≤ p₀)) →
    let P := entrancePressureOperator q t d₀ g
    let out := ordinaryQ0CLM ((symbols e).coeff (θ x).1)
    let E := g x • ordinaryQ0CLM (c q p) (step i P x ξ)
    m ^ p₀ * (Real.sqrt (q.J p) * ‖E‖) ≤
      G * ‖out‖ * C * U * pulledScaledSize q F ε N m x := by
  obtain ⟨C,hC,hbound⟩ := ordinary_tilted_step_bound e hK hrK hgK
  refine ⟨C,hC,?_⟩
  intro q t d₀ g x α i ξ N m ε p₀ G U F p z θ hm hmin hJ he he₁ heq hi hN hx
    hq hZ hg ha hr hG hU hξ P out E
  let c₁ := (symbols e).coeff (θ x).1
  have hgn : g x ≠ 0 := hgK _ hx
  have hθ : DifferentiableAt ℝ θ x :=
    (((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hZ).prodMk
      (hg.prodMk (contDiffAt_pi.mpr ha))).differentiableAt (by simp)
  have hc := ordinary_cut_coeff q p e ε he.ne' heq hr.self_of_nhds
  have hTransfer := entrance_singleton_normalized_test q e
    (ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c₁)) out t d₀ g x i ξ ε he
    (ordinary_units_geometry c₁ ε) (ordinary_units_state c₁ ε he.ne')
    heq hq hZ hg hgn ha hr
  change ordinaryQ0CLM (SmallFrozen.scaleCoeff ε c₁) (step i P x ξ) =
    out (step i (tiltedCoeff e ∘ θ) x (gradientUnits ε ξ)) at hTransfer
  change c q p = SmallFrozen.scaleCoeff ε c₁ at hc
  rw [← hc] at hTransfer
  have hNorm := hbound θ x i (gradientUnits ε ξ) hx hθ
  change ‖out (step i (tiltedCoeff e ∘ θ) x (gradientUnits ε ξ))‖ ≤
    ‖out‖ * (C * ‖withoutExplicitSpacing (step i θ x)‖ * ‖gradientUnits ε ξ‖) at hNorm
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans hG
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans hU
  let B := G * ‖out‖ * C * U
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : ‖E‖ ≤ B * ‖gradientUnits ε ξ‖ := by
    change ‖g x • ordinaryQ0CLM (c q p) (step i P x ξ)‖ ≤ _
    rw [hTransfer, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ G * (‖out‖ * (C * ‖withoutExplicitSpacing (step i θ x)‖ * ‖gradientUnits ε ξ‖)) :=
        mul_le_mul hG hNorm (norm_nonneg _) hG₀
      _ ≤ G * (‖out‖ * (C * U * ‖gradientUnits ε ξ‖)) := by gcongr
      _ = _ := by dsimp [B]; ring
  have hslot := ordinary_singleton_input q F x ε m N α i ξ p₀ hm hmin hJ he.le he₁ hi hN hξ
  rw [← gradientUnits_central] at hslot
  calc
    _ ≤ m ^ p₀ * (Real.sqrt (q.J p) * (B * ‖gradientUnits ε ξ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hm.le _)
    _ = B * (m ^ p₀ * (Real.sqrt (q.J p) * ‖gradientUnits ε ξ‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hslot hB

/-- The actual time mask may use a time-swapped word; its power is exactly
the power of that word. The central time hit has the original power. -/
theorem entrance_ordinary_time_singleton_paid
    (e : Eigen) {K : Set InterceptParam}
    (hK : IsCompact K) (hrK : ∀ p ∈ K, (symbols e).RegularAt p.1)
    (hgK : ∀ p ∈ K, p.2.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (i : Index) (N : ℕ) (m ε G U : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let θ : Point → InterceptParam := fun y =>
      (LowerMatrix.normalized ε (z y),g y,fun k => t y * D (dy k) g y)
    0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    i ∈ α → α.length ≤ N → θ x ∈ K →
    PressureWord.Smooth q p → ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (θ y).1) →
    |g x| ≤ G → ‖withoutExplicitSpacing (step i θ x)‖ ≤ U →
    let ξ := timeMask (jet (α.erase i) (gradient z) x)
    let out := ordinaryQ0CLM ((symbols e).coeff (θ x).1)
    let E := g x • ordinaryQ0CLM (c q p) (step i (entrancePressureOperator q t d₀ g) x ξ)
    m ^ power (none :: α.erase i) * (Real.sqrt (q.J p) * ‖E‖) ≤
      G * ‖out‖ * C * U * pulledScaledSize q F ε N m x := by
  obtain ⟨C,hC,hbound⟩ := entrance_ordinary_masked_singleton_paid e hK hrK hgK
  refine ⟨C,hC,?_⟩
  intro q t d₀ g x α i N m ε G U F p z θ hm hmin hJ he he₁ heq hi hN hx
    hq hZ hg ha hr hG hU ξ out E
  exact hbound q t d₀ g x α i ξ N m ε (power (none :: α.erase i)) G U
    hm hmin hJ he he₁ heq hi hN hx hq hZ hg ha hr hG hU (ordinary_time_mask_slots q F x α i hZ)

/-- On the actual spatial mask, discard the clocks before estimating
the projected source. Thus only normalized state jets occur in the
coefficient bound, and the spatial replacement costs no exponent. -/
theorem entrance_ordinary_spatial_singleton_paid
    (e : Eigen) {K : Set Q} (hK : IsCompact K)
    (hrK : ∀ p ∈ K, (symbols e).RegularAt p) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (i : Index) (N : ℕ) (m ε G U : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    i ∈ α → α.length ≤ N → zN x ∈ K →
    PressureWord.Smooth q p → ContDiffAt ℝ ∞ z x →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    |g x| ≤ G →
    ‖withoutExplicitSpacing (step i zN x,0,0)‖ ≤ U →
    let ξ := spatialMask (jet (α.erase i) (gradient z) x)
    let out := ordinaryQ0CLM ((symbols e).coeff (zN x))
    let E := g x • ordinaryQ0CLM (c q p) (step i (operator q.e ∘ z) x ξ)
    m ^ power α * (Real.sqrt (q.J p) * ‖E‖) ≤
      G * ‖out‖ * C * U * pulledScaledSize q F ε N m x := by
  obtain ⟨C,hC,hbound⟩ := ordinary_unclocked_step_bound e hK hrK
  refine ⟨C,hC,?_⟩
  intro q t d₀ g x α i N m ε G U F p z zN hm hmin hJ he he₁ heq hi hN hx
    hq hZ hr hG hU ξ out E
  let c₁ := (symbols e).coeff (zN x)
  have hzN : ContDiffAt ℝ ∞ zN x :=
    (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hZ
  have hc := ordinary_cut_coeff q p e ε he.ne' heq hr.self_of_nhds
  have hTransfer := ordinary_unclocked_step e c₁ zN x ε he.ne' ξ i hr hzN
  have hεz : SmallFrozen.scaleQ ε ∘ zN = z := by
    funext y
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  rw [hεz, ← heq] at hTransfer
  change c q p = SmallFrozen.scaleCoeff ε c₁ at hc
  rw [← hc] at hTransfer
  have hNorm := hbound zN x i (centralInput ε ξ) hx (hzN.differentiableAt (by simp))
  change ‖out (step i (operator e ∘ zN) x (centralInput ε ξ))‖ ≤
    ‖out‖ * (C * ‖withoutExplicitSpacing (step i zN x,0,0)‖ *
      ‖centralInput ε ξ‖) at hNorm
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans hG
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans hU
  let B := G * ‖out‖ * C * U
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : ‖E‖ ≤ B * ‖centralInput ε ξ‖ := by
    change ‖g x • ordinaryQ0CLM (c q p) (step i (operator q.e ∘ z) x ξ)‖ ≤ _
    rw [hTransfer, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ G * (‖out‖ * (C * ‖withoutExplicitSpacing (step i zN x,0,0)‖ *
          ‖centralInput ε ξ‖)) := mul_le_mul hG hNorm (norm_nonneg _) hG₀
      _ ≤ G * (‖out‖ * (C * U * ‖centralInput ε ξ‖)) := by gcongr
      _ = _ := by dsimp [B]; ring
  have hslot := ordinary_singleton_input q F x ε m N α i ξ (power α)
    hm hmin hJ he.le he₁ hi hN (ordinary_spatial_mask_slots q F x α i hi hZ)
  calc
    _ ≤ m ^ power α * (Real.sqrt (q.J p) * (B * ‖centralInput ε ξ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hm.le _)
    _ = B * (m ^ power α * (Real.sqrt (q.J p) * ‖centralInput ε ξ‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hslot hB

/-- Exact split of the projection of the remaining singleton commutators.
There is only one outer lapse, and no time-operator derivative on the
spatial inputs. -/
theorem entrance_ordinary_clockOther_split (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy j) g z) x) :
    let z := state q ∘ affineClock t d₀ g
    let P := entrancePressureOperator q t d₀ g
    let O := operator q.e ∘ z
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    let out := ordinaryQ0CLM (c q (affineClock t d₀ g x))
    out (g x • clockOther α P z x) =
      α.count none • (g x • out (step none O x (spatialMask (W none)))) +
      ∑ i ∈ Finset.univ.erase (none : Index), α.count i •
        (g x • (out (step i O x (spatialMask (W i))) + out (step i P x (timeMask (W i))))) := by
  intro z P O W out
  have hsplit := entrance_clock_other_spatial_split q t d₀ g x α h hq hg hgn ha
  change clockOther α P z x = _ at hsplit
  rw [hsplit]
  have hc (n : ℕ) (v : State) : g x • (n • v) = n • (g x • v) := smul_comm (g x) n v
  simp only [map_nsmul, map_smul, map_add, map_sum, smul_add, Finset.smul_sum, hc, O, W, P, z]

/-- Use the same lower time mass for an actual projected singleton.
The lapse has already been inserted into E. The only spacing exponent
on the resulting product is the difference of the test and input powers. -/
theorem entrance_ordinary_singleton_work (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (i : Index) (ξ : Grad Q) (m r B : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let G := base q
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let E := g x • ordinaryQ0CLM (c q p) (step i (entrancePressureOperator q t d₀ g) x ξ)
    q.Valid p →
    (∀ j : Axis, PressureEnergy.axis (f.U p) j.succ ≤ 7/4) →
    (∑ j, |a j| ≤ 1/4) →
    (∀ j : Axis, |G.d j p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ r * (Real.sqrt (f.J p) * ‖E‖) ≤ B →
    (m ^ (power α)) ^ 2 * |2 * f.J p * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (power α - r) *
        (m ^ (power α) * mass) * B := by
  intro p G W f a L N₀ mass E hv hs ha hd hmult hmJ hB
  have hp : power α - (power α - r) = r := by ring
  exact entrance_lower_q₀_work_from_projected_norm q t d₀ g x α E m (power α-r) B hm
    hv hs ha hd hmult hmJ (by simpa only [hp] using hB)

end MHDFourCusp.MHD.PressureWord.Top
