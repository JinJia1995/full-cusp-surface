import MHDFourCusp.TiltedGeometryPaidSource
import MHDFourCusp.TiltedGeometryPaidNormal
import MHDFourCusp.TiltedRowData
import MHDFourCusp.TiltedCellCurrent

/-! The three prices apply to the divergence of the physical current.
All derivatives of the word column required in the balance follow
from smoothness of the chart and the explicit lapse. -/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange)
open PressureEnergy (totalDiv)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerClockSlope entranceWordColumn affineGeometricCurrent geometricCurlWork)
open Top.LowerMaterial
open scoped ContDiff

/-- The spatial input already used in the native row supplies the
square-root bound at the physical normal derivative. -/
theorem geometry_dJ_of_regular (d : NativeData) (h : d.Regular) :
    |Top.dJ d.q d.p .a| ≤ Real.sqrt (2*(d.H₁^2/2)) * Real.sqrt d.J := by
  obtain ⟨hg,hdt,hdb,hn⟩ := h.clock.self_of_nhds
  exact geometry_dJ_of_normal_step d.q d.t d.d₀ d.g d.x h.time h.normal hg hdt hdb hn
    h.smooth.valid (h.spacing_deriv normalIndex (by simp [normalIndex]))

theorem geometry_divergence_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (ψ : Point → ℝ) (x : Point)
    (ε m : ℝ) (N : ℕ) (hm : 0 < m)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hψ : ContDiff ℝ ∞ ψ) (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0)
    (hx₀ : -(1/2:ℝ) ≤ ε * ψ x) (hq : Smooth q (affineClock t d₀ (lowerLapse ψ ε) x)) :
    let g := lowerLapse ψ ε
    let p := affineClock t d₀ g x
    let W := entranceWordColumn q t d₀ g
    (∑ α ∈ Hierarchy.positive N, m^(2*power α) *
        |totalDiv (affineGeometricCurrent q (W α) t d₀ g) x|) ≤
      (∑ α ∈ Hierarchy.positive N, m^(2*power α) * |g x * geometrySource q (W α) p|) +
      ∑ α ∈ Hierarchy.positive N, m^(2*power α) *
        |g x * (geometryCoefficient q (W α) p + geometricCurlWork q (W α) p)| := by
  intro g p W
  obtain ⟨hg,_,hi,hdt,hdb⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hx₀
  have hglobal : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hψ)
  obtain ⟨hn,hinv⟩ := hi.self_of_nhds
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  have hw := Top.entranceWordColumn_C1 q t d₀ g α x ht hn hinv hg hglobal.contDiffAt hq
  have h : totalDiv (affineGeometricCurrent q (W α) t d₀ g) x =
      g x * (geometrySource q (W α) p + geometryCoefficient q (W α) p +
        geometricCurlWork q (W α) p) :=
    Top.entrance_geometric_divergence q t d₀ g x α ht hb hy (hg.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      hdt hdb.self_of_nhds hq (hq.frame.smooth hw)
  rw [← mul_add,h,add_assoc,mul_add (g x)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg hm.le _)

theorem geometry_divergence_family (e : Eigen) (K : Set Q) (M L U P B : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) :
    ∃ R C T : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ 0 ≤ T ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (q : Chart) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      let z := LowerMatrix.normalized ε ∘ state q ∘ F
      x ∈ A → -(1/2:ℝ) ≤ ε * ψ x → (∑ i, |lowerClockSlope t g x i|) ≤ 1/4 →
      0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      Smooth q p → z x ∈ K → (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y)) →
      SmallChange.Bounds q p ε P →
      |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 → m ^ low β * ‖jet β z x‖ ≤ U) →
      let S := pulledScaledSize q F ε N m x
      let W := entranceWordColumn q t d₀ g
      let E := ∑ α ∈ Hierarchy.positive N, m^(2*power α) *
        |totalDiv (affineGeometricCurrent q (W α) t d₀ g) x|
      E ≤ (R * m ^ (-(4:ℝ)/5) + C / ε^7 * m ^ (-(1:ℝ)/2) + T * ε * m ^ (-(3/10:ℝ))) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ (R*(2*H)^((1:ℝ)/10)*ε^5 + C*(2*H)^((2:ℝ)/5)*ε^13 +
          T*(2*H)^((3:ℝ)/5)*ε^31) * m ^ (-(9:ℝ)/10) * S^2 := by
  obtain ⟨R,hR,hr⟩ := geometry_source_family e K M L U N t Ξ A hN hU hK hΩ hTest
    ht hb hy hA
  obtain ⟨C,T,hC,hT,hh⟩ := geometry_background_family e K M L U P B N t Ξ A hN hU hK hΩ
    hTest ht hb hy hA
  refine ⟨R,C,T,hR,hC,hT,?_⟩
  intro ψ hmem h₀ hb₀
  have hψ := hmem.smooth
  intro q d₀ x m ε g F p z hx hx₀ htilt hm hmin hJ he he₁ heq hq hk hreg hchange hda hLow S W E
  have hs := geometry_divergence_split q t d₀ ψ x ε m N hm ht hb hy hψ h₀ hb₀ hx₀ hq
  have hsrc := hr ψ hmem h₀ hb₀ q d₀ x m ε hx hx₀ htilt hm hmin hJ he he₁ heq hq hk hreg hLow
  obtain ⟨hbg,hwin⟩ := hh ψ hmem h₀ hb₀ q d₀ x m ε hx hx₀ hm hmin hJ he he₁ heq hq hk hchange hda hLow
  constructor
  · exact hs.trans ((add_le_add hsrc hbg).trans_eq (by rw [← add_mul,add_assoc]))
  · intro H hH hcap
    have hw := entrance_amplitude_window (S:=S) (R:=2*H) (β:=(4:ℝ)/5) (γ:=(9:ℝ)/10) 0 5
      hm he (by positivity) hR hcap (by norm_num) (by norm_num)
    rw [pow_zero,div_one,show (9:ℝ)/10 - 4/5 = 1/10 by norm_num,← neg_div,← neg_div] at hw
    exact hs.trans ((add_le_add (hsrc.trans hw) (hwin H hH hcap)).trans_eq
      (by rw [← add_mul,← add_mul,add_assoc]))

theorem geometry_divergence_uniform (e : Eigen) (K : Set Q) (M L U P B : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0) :
    ∃ R C T : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ 0 ≤ T ∧
    ∀ (q : Chart) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      let z := LowerMatrix.normalized ε ∘ state q ∘ F
      x ∈ A → -(1/2:ℝ) ≤ ε * ψ x → (∑ i, |lowerClockSlope t g x i|) ≤ 1/4 →
      0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      Smooth q p → z x ∈ K → (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y)) →
      SmallChange.Bounds q p ε P →
      |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 → m ^ low β * ‖jet β z x‖ ≤ U) →
      let S := pulledScaledSize q F ε N m x
      let W := entranceWordColumn q t d₀ g
      let E := ∑ α ∈ Hierarchy.positive N, m^(2*power α) *
        |totalDiv (affineGeometricCurrent q (W α) t d₀ g) x|
      E ≤ (R * m ^ (-(4:ℝ)/5) + C / ε^7 * m ^ (-(1:ℝ)/2) + T * ε * m ^ (-(3/10:ℝ))) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ (R*(2*H)^((1:ℝ)/10)*ε^5 + C*(2*H)^((2:ℝ)/5)*ε^13 +
          T*(2*H)^((3:ℝ)/5)*ε^31) * m ^ (-(9:ℝ)/10) * S^2 := by
  obtain ⟨R,C,T,hR,hC,hT,h⟩ := geometry_divergence_family e K M L U P B N t (.fixed ψ hψ) A
    hN hU hK hΩ hTest ht hb hy hA
  exact ⟨R,C,T,hR,hC,hT,h ψ (ClockProfiles.fixed_mem ψ hψ) h₀ hb₀⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_divergence_family
