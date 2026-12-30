import MHDFourCusp.TiltedJointFinePaid
import MHDFourCusp.TiltedJointEntryCollar
import MHDFourCusp.TiltedJointFaces
import MHDFourCusp.TiltedJointGrowth

/-!
# Joint prefix bound from a physical entrance

Fix the compact sets, the low jets and the clock family before choosing the
order. The height, width and bounds for the intermediate derivatives
may depend on that order. The amplitude is chosen last, uniformly in the
profile, the cut, the positive prefix and its terminal spacing.

The first-jet drift, the strip jets and the exterior jets remain inputs
here. No pointwise estimate on any differentiated source, signed face,
rate of the minimum or exponential amplification is an input.
-/
set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Box event)
open PressureRows (Axis dy db Eigen)
open Divergence (dt)
open LowerMaterial
open Recovery.Product
open MHDFourCusp.Terminal.ClockVariation (cutoff)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open scoped ContDiff

/-- The only occurrences of the varying multiplier height in the
amplification come in the product ν ε. In particular the radius below
does not depend on a choice of physical chart. -/
theorem cut_prices (w : RowBounds) (N : ℕ)
    (κ R M L P A B H c ν₀ Γ R₀ Cₐ F : ℝ) :
    ∃ r > (0:ℝ), ∀ ε, 0 < ε → ε ≤ r → ∀ k : Cut, k.N = N → k.ν = ν₀/ε →
      let a := k.backgroundCost A P B (Real.sqrt (L^2*M)) H ε (k.transverseCost w P Γ)
      let d := k.spacingCost w P A + k.curlCost P A B Γ ε
      let y := k.sideCost P A B Γ
      let z := k.roughRate M L A P B R₀
      exponentBound κ R ε
        (cost M L*(a+(supplement a (Cₐ*ε^5) (F*ε^5)+Cₐ*ε^5)))
        (cost M L*(d+(supplement d y 0+y)))
        (cost M L*(c*B+(supplement (c*B) z 0+z))) ≤ Real.log 2 := by
  let S := rowSourceCost (N-1) w.low w.force w.op w.mask w.branch w.tiltedD w.derivative
  let Z := (1+P) * (S + (N:ℝ)*(w.tiltedD*w.derivative))
  let E := (Hierarchy.lower N).card * (w.lapse * (2*Z + P^2 * (16 * (2:ℝ)^N * Γ)))
  let a := (Hierarchy.lower N).card * (entranceCrossCost A P B +
    materialCost A P B (Real.sqrt (L^2*M)) H ν₀) + materialLoadCost A P * E
  let W := timeSlotCost P w.tiltedD w.unit w.unitD w.derivative w.spacing
  let d := (Hierarchy.lower N).card * (8*A * curlColumnCost P * (w.lapse*P*(N*W)))
  let y := (StripNorm.topWords Index N).card * sideCurlCost N P A B Γ
  let z := (StripNorm.topWords Index N).card *
    (roughCost A P B * Real.sqrt (L*StripNorm.testedCost M L) * R₀)
  obtain ⟨r,hr,hs⟩ := small_joint_prices κ R (cost M L) a d (c*B) B Γ
    (normalCurlFactor N P A) Cₐ F y z
  refine ⟨r,hr,?_⟩
  intro ε he hε k hn hν
  unfold backgroundCost transverseCost sourceCost spacingCost curlCost sideCost roughRate
  rw [hn,hν,div_mul_cancel₀ _ he.ne']
  exact hs ε he.le hε

/-- The joint row threshold strengthens the requested multiplier plan.
Keep the same height and width when forgetting the internal costs. -/
private theorem requested_plan {G₀ L₁ H₁ c Λ X A B C R ν₀ Δ : ℝ}
    (h : LowerMatrix.Plan G₀ L₁ H₁ c
      (LowerMatrix.jointThreshold (max Λ X) A B C R) ν₀ Δ) :
    LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ := by
  have hΛ : Λ ≤ LowerMatrix.jointThreshold (max Λ X) A B C R :=
    ((le_max_left Λ X).trans (le_max_left _ _)).trans (le_max_left _ _)
  exact ⟨h.compression,h.strength,h.width,(max_le_max hΛ le_rfl).trans h.central,
    h.small,h.tiny⟩

/-- The incoming clock, the small angle, the material background,
the signed fine row and all three normal faces are evaluated on
one cut. The final upper bound uses only the initial slice and a
uniform variation/jet bound on the transition region. -/
theorem uniform_from_entry_family (i : Family) (e : Eigen) {K W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hX : IsCompact X)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 1 ≤ V) (hρ : 0 < ρ) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ U : ℝ, V ≤ U →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = U ∧
    ∀ (c δ G₀ L₁ H₁ Λ K₀ G₁ : ℝ), 0 < c → 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ ∧
    ∀ (d Y Z : ℝ), 0 < d → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ, Ξ.Mem ψ →
    (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
    (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    ∀ (k : Cut) (b B : Box) (σ r r₁ r₂ r₃ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.N = N → k.t = t → k.q.e = w.e.scaled ε →
      k.ν = ν₀/ε → LowerMatrix.Profile k.cut (Δ*ε^2) →
      b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2) →
      k.EntryData b B i ψ σ ε K₀ G₁ → PressureTrace i B k.q ε r₁ r₂ →
      k.Periodic b → b.On (fun x => x ∈ X) →
      (∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4) →
      b.On (fun x => k.Incoming x ε D c r) →
      b.On (fun x => k.FirstDrift x ε) →
      b.On (fun x => k.PressureJets w x (m (x none)) ε V ρ) →
      d*ε^2 ≤ r₃ → b.χ = cutoff r₃ → Hierarchy.cutVariation b ≤ Z →
      (∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
        ∀ α ∈ Hierarchy.positive k.N, ‖pulledStateJet k.q k.F α (event s z)‖ ≤ Y) →
      ∀ s ∈ Icc b.start b.stop,
        0 ≤ (∫ u in b.start..s, b.mass (k.dissipation m (clockFactor i*ε)) u) ∧
        k.energy b m s + (∫ u in b.start..s,
          b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m b.start + Q₀*ε^45) := by
  have hD' : 1 ≤ D+1 := by linarith only [hD]
  obtain ⟨M,L,P,A,H,R,G,B₀,Bc,T,hP,hA,hH,_,hBc,hT,htest,hlocal,cal⟩ :=
    material_before_order_family t Ξ reg hΩ hX hD' hV hρ
  let basis : NativeData.TopBasis := ⟨e,K,M,L,G,A⟩
  obtain ⟨ε₀,hε₀,ℓ,hℓ,hf⟩ :=
    fine_paid_family basis t Ξ reg hX hD' i.k_pos.le
  have hL := zero_le_one.trans htest.metric
  have hcost := zero_le_one.trans (cost_one htest.major htest.metric)
  have hcrit : 0 ≤ ℓ+(T+defectCost L P A Bc (H*(D+1))) := by
    have hp := zero_le_one.trans hP
    unfold defectCost derivativeCost symbolCost
    positivity
  obtain ⟨n,hn⟩ := Top.threshold (ℓ+(T+defectCost L P A Bc (H*(D+1)))) (clockFactor i)
  refine ⟨max 32 n,le_max_left _ _,?_⟩
  intro N hN U hU
  have h32 := (le_max_left _ _).trans hN
  obtain ⟨w,we,wK,wu,wg,wb,hw⟩ := cal N U hU
  obtain ⟨ψ₀,hmem₀⟩ := Ξ.some_mem
  have hw₀ := hw ψ₀ hmem₀
  have hlow := hw₀.major.trans hw₀.low
  have hbas : (⟨w.e,w.region,M,L,w.lapse,A⟩ : NativeData.TopBasis) = basis := by
    rw [we,wK,wg]
  obtain ⟨F,_,fine⟩ := hf w N M L P A hbas hlow (by omega)
  obtain ⟨R₀,Γ,Cₐ,_,_,_,comb⟩ := combined_family w N M L P i.k t Ξ X (by omega)
    hlow i.k_pos.le hw₀.region.compact (by rw [wK]; exact hΩ) hw₀.test ht hb hy hX
  obtain ⟨rA,hrA,angle⟩ := small_angle_family t Ξ (Real.sqrt (L^2*M)) hX
  obtain ⟨C,hC,profile⟩ := short_profile_family t Ξ hX D
  refine ⟨w,we,wK,wu,?_⟩
  intro c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hΔ,plan⟩ := w.material_plan N G₀ Λ M L A P H R hL₁ hH₁ hc hδ
  obtain ⟨rP,hrP,prices⟩ := cut_prices w N (clockFactor i) (2*i.k) M L P A
    (w.cutDerivativeCost P H) (w.metricDerivativeCost H) c ν₀ Γ R₀ Cₐ F
  -- Only the order is used to index the numerical plan; its positivity
  -- must be available even before a physical chart has been constructed.
  have indexPlan := plan ⟨⟨0,0,e⟩,t,0,ψ₀,id,ν₀,N⟩ rfl
  refine ⟨ν₀,Δ,indexPlan.strength,indexPlan.width,hΔ,requested_plan indexPlan,?_⟩
  intro d Y Z hd hY
  obtain ⟨rC,hrC,hr₁,margin⟩ := four_entry_collar_margins (fun _ => K₀)
    (fun _ => G₁) (fun _ => d) (fun _ => hd)
  refine ⟨faceEnvelope N Z M A P (w.cutDerivativeCost P H) Y (collarFloor i d) *
    (2*i.k/clockFactor i),?_⟩
  filter_upwards [profile,Ioo_mem_nhdsGT hε₀,Ioo_mem_nhdsGT hrA,Ioo_mem_nhdsGT hrP,
    Ioo_mem_nhdsGT hrC] with ε hpr hef hea hep hec
  intro ψ hmem htime hnormal
  have hψ := hmem.smooth
  have h₀ := fun x => invariant_derivative ψ x dt (hψ.differentiable (by simp) x) (htime x)
  have hb₀ := fun x => invariant_derivative ψ x db (hψ.differentiable (by simp) x) (hnormal x)
  intro k b B σ r r₁ r₂ r₃ m hkn hkt heq hν hcut hlabel entry trace per hx hspeed hi
    drift jets hwidth hχ hv hj s hs
  have he : 0 < ε := hec.1
  have he₁ : ε ≤ 1 := hec.2.le.trans hr₁
  obtain ⟨hsmall,hmargin⟩ := margin ε he hec.2.le i
  obtain ⟨clock,sign⟩ := entry.entry_clock he he₁ hsmall drift
  have start : m b.start ≤ 2*i.k*ε^50 := (entry.initial_cap he he₁).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) i.k_pos.le)
      (pow_nonneg he.le _))
  have short := entry.short_window he clock
  have hp := entry.lapse
  have kb : k.t db = 0 := by rw [hkt]; exact hb
  have ky : ∀ j : Axis, k.t (dy j) = 0 := by rw [hkt]; exact hy
  have pr : ∀ x ∈ X, |k.t x| ≤ 2*ε^50 →
      1/2 ≤ k.g x ∧ ∀ j : Axis, |k.a x j| ≤ C*ε^5 := by
    unfold a
    rw [hkt,hp]
    exact hpr.2.2 ψ hmem
  have hl u hu z hz := pr _ (hx u hu z hz) (short u hu z hz)
  have lapse : b.On (fun x => 1/2 ≤ k.g x) := fun u hu z hz => (hl u hu z hz).1
  have low : b.On (fun x => SmallCoefficient.Low k.q (k.F x) ε (D+1)) := by
    intro u hu z hz
    exact (physical_from_entry hp hψ htime hnormal entry.time kb ky he he₁ hD hC
      hpr.1 (hl u hu z hz).1 (hl u hu z hz).2 (entry.chart u hu z hz).self_of_nhds
      (hi u hu z hz) (drift u hu z hz)).1
  have hcal : w.Calibration k.t ψ X W k.N M L P A H R (D+1) V ρ B₀ := by
    rw [hkt,hkn]
    exact hw ψ hmem
  have box := material_box_from_entry (m := m) hcal
    hp hψ htime hnormal entry.time kb ky he he₁ heq (by omega) hD hH hC hpr.1 hpr.2.1
    pr hspeed hx short hi drift jets (plan k hkn) hν hcut hlabel
  have hc₀ := fine_large he hcrit (hn N ((le_max_right _ _).trans hN))
  rw [← wb,← hkn] at hc₀
  rw [← wb] at hlocal
  have hangle : b.On (k.smallAngle (Real.sqrt (L^2*M))) :=
    fun u hu z hz => angle ψ hmem k ε hkt hp he hea.2.le _ (hx u hu z hz)
  have hcollar := entry.trace_collar he he₁ hsmall hmargin drift hd hwidth hχ trace
  obtain ⟨hΛ,hprice,hface⟩ := faces_prefix clock box.core hY (collarFloor_pos i hd) hv
    (fun u hu z hz hn' => ⟨hcollar u hu z hz (Or.inr hn'),hj u hu z hz hn'⟩)
  let B' := w.cutDerivativeCost P H
  let back := k.backgroundCost A P B' (Real.sqrt (L^2*M)) (w.metricDerivativeCost H) ε
    (k.transverseCost w P Γ)
  let space := k.spacingCost w P A + k.curlCost P A B' Γ ε
  let side := k.sideCost P A B' Γ
  let rough := k.roughRate M L A P B' R₀
  have h₉ := supplement_nonneg back (Cₐ*ε^5) (F*ε^5)
  have h₄ := supplement_nonneg space side 0
  have h₁ := supplement_nonneg (c*B') rough 0
  have hpaid := fine ψ hmem k b m ε c B' (Real.sqrt (L^2*M)) (k.coefficientBudget w M L P)
    (clockFactor i*ε) hkn hkt hp hef.2.le hx lapse start box.regular clock box.core box.germs
    low hangle sign back (Cₐ*ε^5) space side (c*B') rough
  have bound₀ := comb ψ hmem h₀ hb₀ k b m ε A hkn hkt hp hx lapse start box.regular per clock box.core
    box.germs box.background le_rfl box.top_nonneg box.top hlocal hc₀.1 hc₀.2
    h₉ h₄ h₁ hΛ hface hpaid hs
  have ha := left_mem_Icc.mpr b.time
  have hm := (clock.pos _ ha).le
  have hE := (per.regular box.core box.germs).energy_nonneg ha hm
    (fun z hz => (box.core _ ha z hz).point)
  have hR : 0 ≤ 2*i.k := mul_nonneg (by norm_num) i.k_pos.le
  have twice := bound_twice he (clockFactor_pos i) hR (mul_nonneg hcost h₉)
    (mul_nonneg hcost h₄) (mul_nonneg hcost h₁) hm start
    (prices ε he hep.2.le k hkn hν) hE hΛ hs.1
  have gain := face_gain clock (clockFactor_pos i) he start hs hΛ hprice hR
  constructor
  · apply intervalIntegral.integral_nonneg hs.1
    intro u hu
    refine setIntegral_nonneg measurableSet_Icc ?_
    intro z hz
    exact mul_nonneg (sq_nonneg _) ((box.core u (Icc_subset_Icc_right hs.2 hu) z hz).retained_nonneg
      clock.rate)
  refine (bound₀.trans twice).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by norm_num))
  simpa only [hkn] using gain

theorem uniform_from_entry (i : Family) (e : Eigen) {K W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {D V ρ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 1 ≤ V) (hρ : 0 < ρ) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ U : ℝ, V ≤ U →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = U ∧
    ∀ (c δ G₀ L₁ H₁ Λ K₀ G₁ : ℝ), 0 < c → 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ ∧
    ∀ (d Y Z : ℝ), 0 < d → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (k : Cut) (b B : Box) (σ r r₁ r₂ r₃ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.N = N → k.t = t → k.q.e = w.e.scaled ε →
      k.ν = ν₀/ε → LowerMatrix.Profile k.cut (Δ*ε^2) →
      b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2) →
      k.EntryData b B i ψ σ ε K₀ G₁ → PressureTrace i B k.q ε r₁ r₂ →
      k.Periodic b → b.On (fun x => x ∈ X) →
      (∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4) →
      b.On (fun x => k.Incoming x ε D c r) →
      b.On (fun x => k.FirstDrift x ε) →
      b.On (fun x => k.PressureJets w x (m (x none)) ε V ρ) →
      d*ε^2 ≤ r₃ → b.χ = cutoff r₃ → Hierarchy.cutVariation b ≤ Z →
      (∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
        ∀ α ∈ Hierarchy.positive k.N, ‖pulledStateJet k.q k.F α (event s z)‖ ≤ Y) →
      ∀ s ∈ Icc b.start b.stop,
        0 ≤ (∫ u in b.start..s, b.mass (k.dissipation m (clockFactor i*ε)) u) ∧
        k.energy b m s + (∫ u in b.start..s,
          b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m b.start + Q₀*ε^45) := by
  obtain ⟨n,hn,cal⟩ := uniform_from_entry_family i e t (.fixed ψ hψ)
    reg hΩ hX ht hb hy hD hV hρ
  refine ⟨n,hn,?_⟩
  intro N hN U hU
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN U hU
  refine ⟨w,we,wK,wu,?_⟩
  intro c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν,hΔ,hwidth,plan,fee⟩ := prices c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hwidth,plan,?_⟩
  intro d Y Z hd hY
  obtain ⟨Q₀,h⟩ := fee d Y Z hd hY
  exact ⟨Q₀,h.mono fun _ hε => hε ψ (ClockProfiles.fixed_mem ψ hψ) htime hnormal⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.uniform_from_entry_family
