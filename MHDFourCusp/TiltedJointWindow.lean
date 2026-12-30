import MHDFourCusp.TiltedGeometryPaidDivergence
import MHDFourCusp.TiltedJointCombined

/-! # Companion currents on the entrance window

The row, clock and work constants are chosen before the cut and the
amplitude. The geometric normal derivative uses exactly the spacing
constant of the native row, with no separate curvature assumption.
-/

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology Set
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def CompanionWindow (w : RowBounds) (N : ℕ) (M L P H : ℝ)
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (X : Set Point)
    (hN : 0 < N) (hU : 1 ≤ w.low) (hH : 0 ≤ H)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0) : Prop :=
    ∃ R Γ C : ℝ, 0 ≤ R ∧ 0 ≤ Γ ∧ 0 ≤ C ∧
    ∀ (k : Cut) (b : Box) (m : ℝ → ℝ) (ε A : ℝ),
      k.N = N → k.t = t → k.g = lowerLapse ψ ε →
      b.On (fun x => x ∈ X) → b.On (fun x => 1/2 ≤ k.g x) →
      b.On (fun x => m (x none) ≤ 2*H*ε^50) →
      b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular) →
      b.On (fun x => k.weakRows (m (x none)) ε R x) ∧
      b.On (fun x => normalClockSize k.t k.g k.N x ≤ ε*Γ) ∧
      b.On (fun x => k.valueWork (m (x none)) x + k.geometryWork (m (x none)) x ≤
        C*ε^5 * m (x none) ^ (-(9:ℝ)/10) * (k.packed ε (m (x none)) x)^2)

private theorem companion_prices {ε m S V G a b c d : ℝ}
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : V ≤ a*ε^19 * m ^ (-(9:ℝ)/10) * S^2)
    (hg : G ≤ (b*ε^5 + c*ε^13 + d*ε^31) * m ^ (-(9:ℝ)/10) * S^2) :
    V + G ≤ (a + (b + c + d))*ε^5 * m ^ (-(9:ℝ)/10) * S^2 := by
  have h₁ : ε^19 ≤ ε^5 := pow_le_pow_of_le_one he.le he₁ (by decide)
  have h₂ : ε^13 ≤ ε^5 := pow_le_pow_of_le_one he.le he₁ (by decide)
  have h₃ : ε^31 ≤ ε^5 := pow_le_pow_of_le_one he.le he₁ (by decide)
  refine (add_le_add hv hg).trans ?_
  rw [← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hm.le _)) (sq_nonneg _)
  simp only [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hc))
      (mul_le_mul_of_nonneg_left h₃ hd))

/-- The geometric work in the balance is signed. Take absolute values
only after differentiating the actual current on the cut. -/
theorem geometryWork_le (k : Cut) (m : ℝ) (x : Point) (hm : 0 < m) :
    k.geometryWork m x ≤ ∑ α ∈ Hierarchy.positive k.N,
      m^(2*power α) * |totalDiv (k.geomFlux α) x| :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hm.le _)

theorem companion_family (w : RowBounds) (N : ℕ) (M L P H : ℝ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (X : Set Point)
    (hN : 0 < N) (hU : 1 ≤ w.low) (hH : 0 ≤ H)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X) :
    ∃ R Γ C : ℝ, 0 ≤ R ∧ 0 ≤ Γ ∧ 0 ≤ C ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (k : Cut) (b : Box) (m : ℝ → ℝ) (ε A : ℝ),
      k.N = N → k.t = t → k.g = lowerLapse ψ ε →
      b.On (fun x => x ∈ X) → b.On (fun x => 1/2 ≤ k.g x) →
      b.On (fun x => m (x none) ≤ 2*H*ε^50) →
      b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular) →
      b.On (fun x => k.weakRows (m (x none)) ε R x) ∧
      b.On (fun x => normalClockSize k.t k.g k.N x ≤ ε*Γ) ∧
      b.On (fun x => k.valueWork (m (x none)) x + k.geometryWork (m (x none)) x ≤
        C*ε^5 * m (x none) ^ (-(9:ℝ)/10) * (k.packed ε (m (x none)) x)^2) := by
  obtain ⟨R,hR,hr⟩ := geometry_rows_family w.e w.region w.low N t Ξ X hN hU hK
    hTest.regular ht hb hy hX
  obtain ⟨Γ,hΓ,hclock⟩ := normal_curl_clock_family t Ξ N hN hX
  obtain ⟨V,hV,hvalue⟩ := primal_paid_family w.e w.region N w.low Ξ X hN hU hK
    hTest.regular hX
  obtain ⟨U,C,T,hU',hC,hT,hgeom⟩ := geometry_divergence_family w.e w.region M L w.low P
    (w.spacing^2/2) N t Ξ X hN hU hK hΩ hTest ht hb hy hX
  refine ⟨R,Γ,V*(2*H)^((2:ℝ)/5) + (U*(2*H)^((1:ℝ)/10) +
    C*(2*H)^((2:ℝ)/5) + T*(2*H)^((3:ℝ)/5)),hR,hΓ,by positivity,?_⟩
  intro ψ hmem h₀ hb₀
  have hr := hr ψ hmem h₀ hb₀
  have hclock := hclock ψ hmem
  have hvalue := hvalue ψ hmem h₀
  have hgeom := hgeom ψ hmem h₀ hb₀
  rintro ⟨q,t',d₀,g,χ,ν,n⟩ b m ε A hn ht' hg hx hl hcap hd
  change n = N at hn
  change t' = t at ht'
  change g = lowerLapse ψ ε at hg
  subst n t' g
  let k : Cut := ⟨q,t,d₀,lowerLapse ψ ε,χ,ν,N⟩
  have hl' : b.On (fun x => -(1/2:ℝ) ≤ ε * ψ x) := by
    intro u hu z hz
    have h : 1/2 ≤ 1 + ε * ψ (event u z) := hl u hu z hz
    linarith only [h]
  refine ⟨?_,?_,?_⟩
  · intro u hu z hz α hα
    have h := hd u hu z hz
    obtain ⟨hα₀,hα₁⟩ := normal_curl_top_lengths hN α hα
    exact hr q d₀ (event u z) (m (event u z none)) ε (hx u hu z hz) (hl' u hu z hz)
      h.tilt h.lower h.min h.spacing h.amp h.amp_le h.units h.smooth h.center h.normalized
      h.low_jets α hα₀ hα₁
  · intro u hu z hz
    have h := hd u hu z hz
    exact hclock ε h.amp.le h.amp_le _ (hx u hu z hz) (hl' u hu z hz)
  · intro u hu z hz
    let x := event u z
    let r := m (x none)
    have h : (k.row w x r ε M L P A).Regular := hd u hu z hz
    have hv := hvalue q t d₀ x r ε (hx u hu z hz) (hl' u hu z hz) h.lower h.min
      h.spacing h.amp h.amp_le h.units ht (hy 0) h.smooth h.center h.low_jets
    have hg := hgeom q d₀ x r ε (hx u hu z hz) (hl' u hu z hz) h.tilt h.lower h.min
      h.spacing h.amp h.amp_le h.units h.smooth h.center h.normalized h.physical
      (geometry_dJ_of_regular _ h) h.low_jets
    exact companion_prices (m:=r) (ε:=ε) (S:=k.packed ε r x)
      (a:=V*(2*H)^((2:ℝ)/5)) (b:=U*(2*H)^((1:ℝ)/10))
      (c:=C*(2*H)^((2:ℝ)/5)) (d:=T*(2*H)^((3:ℝ)/5))
      h.lower h.amp h.amp_le (by positivity) (by positivity) (by positivity)
      (hv.2 H hH (hcap u hu z hz))
      ((k.geometryWork_le r x h.lower).trans (hg.2 H hH (hcap u hu z hz)))

theorem companion_window (w : RowBounds) (N : ℕ) (M L P H : ℝ)
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (X : Set Point)
    (hN : 0 < N) (hU : 1 ≤ w.low) (hH : 0 ≤ H)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0) :
    CompanionWindow w N M L P H t ψ X hN hU hH hK hΩ hTest ht hb hy hX hψ h₀ hb₀ := by
  obtain ⟨R,Γ,C,hR,hΓ,hC,h⟩ :=
    companion_family w N M L P H t (.fixed ψ hψ) X hN hU hH hK hΩ hTest ht hb hy hX
  exact ⟨R,Γ,C,hR,hΓ,hC,h ψ (ClockProfiles.fixed_mem ψ hψ) h₀ hb₀⟩

open MeasureTheory
open Closing (combinedRate)

/-- A cap at the entrance suffices, including when minimizers switch.
Only the one-sided derivative in `Time.Clock` is used. -/
theorem clock_window {b : Box} {m : ℝ → ℝ} {c₀ H ε : ℝ}
    (hc : Time.Clock m b.start b.stop c₀) (hstart : m b.start ≤ 2*H*ε^50) :
    b.On (fun x => m (x none) ≤ 2*H*ε^50) := by
  intro u hu z _
  change m (event u z none) ≤ 2*H*ε^50
  rw [event_none]
  refine le_trans ?_ hstart
  apply Time.nonincrease hu.1 (hc.cont.mono (Icc_subset_Icc_right hu.2))
  intro v hv
  obtain ⟨d,hd,hd'⟩ := hc.falls v ⟨hv.1,lt_of_lt_of_le hv.2 hu.2⟩
  exact ⟨d,hd,hd'.trans (neg_nonpos.mpr hc.rate.le)⟩

private theorem add_companion {f d a S m C H₉ H₄ H₁ : ℝ}
    (hf : f ≤ d + combinedRate H₉ H₄ H₁ m * S^2)
    (ha : a ≤ C * m ^ (-(9:ℝ)/10) * S^2) :
    f + a ≤ d + combinedRate (H₉+C) H₄ H₁ m * S^2 := by
  refine (add_le_add hf ha).trans_eq ?_
  unfold combinedRate
  ring

/-- One choice of constants for every prefix and every amplitude.
The remaining pointwise estimate is solely on the signed fine work;
in particular neither a weak row estimate nor a bound on the
companion divergence is assumed. -/
theorem combined_family (w : RowBounds) (N : ℕ) (M L P H : ℝ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (X : Set Point)
    (hN : 0 < N) (hU : 1 ≤ w.low) (hH : 0 ≤ H)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X) :
    ∃ R₀ Γ Cₐ : ℝ, 0 ≤ R₀ ∧ 0 ≤ Γ ∧ 0 ≤ Cₐ ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (k : Cut) (b : Box) (m : ℝ → ℝ) (ε A : ℝ),
      k.N = N → k.t = t → k.g = lowerLapse ψ ε →
      b.On (fun x => x ∈ X) → b.On (fun x => 1/2 ≤ k.g x) →
      m b.start ≤ 2*H*ε^50 →
      b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular) →
      ∀ {s c B K C L₀ c₀ H' R D H₉ H₄ H₁ Λ T H₀ : ℝ},
      k.Periodic b → Time.Clock m b.start b.stop c₀ →
      b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C) →
      b.On k.Germs → b.On (fun x => k.BackgroundData x ε c M L A P H' R D) →
      k.coefficientBudget w M L P ≤ C →
      0 ≤ H₀ → b.On (fun x => MetricDerivative k.G (k.F x) (H₀*ε)) →
      localTest M L P A B T →
      0 ≤ L₀+(T+defectCost L P A B H₀)*ε →
      Large k.N (L₀+(T+defectCost L P A B H₀)*ε) c₀ →
      0 ≤ k.backgroundCost A P B K H' ε (k.transverseCost w P Γ)+(H₉+Cₐ*ε^5) →
      0 ≤ k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ) →
      0 ≤ c*B+(H₁+k.roughRate M L A P B R₀) → 0 ≤ Λ →
      (∀ u ∈ Ico b.start b.stop, k.faces b (m u) u ≤ Λ) →
      (∀ u ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
        v ≤ -c₀ → ∀ z ∈ Icc b.lo b.hi,
          let x := event u z
          k.fineExcess (m u) v L₀ x ≤ k.retained (m u) c₀ x +
            combinedRate H₉ H₄ H₁ (m u) * (k.packed ε (m u) x)^2) →
      s ∈ Icc b.start b.stop →
      k.energy b m s + (∫ u in b.start..s, b.mass (k.dissipation m c₀) u) ≤
        k.bound b m c₀ M L (k.backgroundCost A P B K H' ε (k.transverseCost w P Γ)+(H₉+Cₐ*ε^5))
          (k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ))
          (c*B+(H₁+k.roughRate M L A P B R₀)) Λ s := by
  obtain ⟨R₀,Γ,Cₐ,hR,hΓ,hCₐ,hwin⟩ :=
    companion_family w N M L P H t Ξ X hN hU hH hK hΩ hTest ht hb hy hX
  refine ⟨R₀,Γ,Cₐ,hR,hΓ,hCₐ,?_⟩
  intro ψ hmem h₀ hb₀ k b m ε A hn hkt hkg hx hl hstart hd s c B K C L₀ c₀ H' R D H₉ H₄ H₁ Λ T H₀
    h hc hp hg ha hC hH₀ hf hlocal hL hlarge h₉ h₄ h₁ hΛ hface hfine hs
  obtain ⟨hr,hclock,haux⟩ := hwin ψ hmem h₀ hb₀ k b m ε A hn hkt hkg hx hl (clock_window hc hstart) hd
  have hclock' : b.On (fun x => normalClockSize k.t k.g k.N x ≤ Γ) :=
    fun u hu z hz => (hclock u hu z hz).trans
      (mul_le_of_le_one_left hΓ (hd u hu z hz).amp_le)
  refine h.combined hc hp hd hg ha hclock' hC hH₀ hf hlocal hR hr hL hlarge
    h₉ h₄ h₁ hΛ hface ?_ hs
  intro u hu v hv hv' z hz
  have haux' := haux u (Ico_subset_Icc_self hu) z hz
  dsimp only at haux'
  rw [event_none] at haux'
  exact add_companion (hfine u hu v hv hv' z hz) haux'

theorem combined_window (w : RowBounds) (N : ℕ) (M L P H : ℝ)
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (X : Set Point)
    (hN : 0 < N) (hU : 1 ≤ w.low) (hH : 0 ≤ H)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0) :
    ∃ R₀ Γ Cₐ : ℝ, 0 ≤ R₀ ∧ 0 ≤ Γ ∧ 0 ≤ Cₐ ∧
    ∀ (k : Cut) (b : Box) (m : ℝ → ℝ) (ε A : ℝ),
      k.N = N → k.t = t → k.g = lowerLapse ψ ε →
      b.On (fun x => x ∈ X) → b.On (fun x => 1/2 ≤ k.g x) →
      m b.start ≤ 2*H*ε^50 →
      b.On (fun x => (k.row w x (m (x none)) ε M L P A).Regular) →
      ∀ {s c B K C L₀ c₀ H' R D H₉ H₄ H₁ Λ T H₀ : ℝ},
      k.Periodic b → Time.Clock m b.start b.stop c₀ →
      b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C) →
      b.On k.Germs → b.On (fun x => k.BackgroundData x ε c M L A P H' R D) →
      k.coefficientBudget w M L P ≤ C →
      0 ≤ H₀ → b.On (fun x => MetricDerivative k.G (k.F x) (H₀*ε)) →
      localTest M L P A B T →
      0 ≤ L₀+(T+defectCost L P A B H₀)*ε →
      Large k.N (L₀+(T+defectCost L P A B H₀)*ε) c₀ →
      0 ≤ k.backgroundCost A P B K H' ε (k.transverseCost w P Γ)+(H₉+Cₐ*ε^5) →
      0 ≤ k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ) →
      0 ≤ c*B+(H₁+k.roughRate M L A P B R₀) → 0 ≤ Λ →
      (∀ u ∈ Ico b.start b.stop, k.faces b (m u) u ≤ Λ) →
      (∀ u ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
        v ≤ -c₀ → ∀ z ∈ Icc b.lo b.hi,
          let x := event u z
          k.fineExcess (m u) v L₀ x ≤ k.retained (m u) c₀ x +
            combinedRate H₉ H₄ H₁ (m u) * (k.packed ε (m u) x)^2) →
      s ∈ Icc b.start b.stop →
      k.energy b m s + (∫ u in b.start..s, b.mass (k.dissipation m c₀) u) ≤
        k.bound b m c₀ M L (k.backgroundCost A P B K H' ε (k.transverseCost w P Γ)+(H₉+Cₐ*ε^5))
          (k.spacingCost w P A+k.curlCost P A B Γ ε+(H₄+k.sideCost P A B Γ))
          (c*B+(H₁+k.roughRate M L A P B R₀)) Λ s := by
  obtain ⟨R,Γ,C,hR,hΓ,hC,h⟩ :=
    combined_family w N M L P H t (.fixed ψ hψ) X hN hU hH hK hΩ hTest ht hb hy hX
  exact ⟨R,Γ,C,hR,hΓ,hC,h ψ (ClockProfiles.fixed_mem ψ hψ) h₀ hb₀⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.companion_family

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.combined_family
