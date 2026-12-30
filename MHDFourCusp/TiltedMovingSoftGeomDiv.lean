import MHDFourCusp.TiltedMovingSoftGeomSource
import MHDFourCusp.TiltedMovingSoftGeomUniform
import MHDFourCusp.TiltedGeometryPaidDivergence

/-!
# Full geometric work under separate derivative and spacing weights
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open Top.LowerMaterial
open Top.Joint.Higher (plainRaw plainSize plainDensity plain_geometry_and_state)
open scoped ContDiff
open Top (lowerClockSlope entranceWordColumn geometricCurlWork)
open PressureEnergy (Graph Col)
open PressureEnergy (totalDiv)
open Top (affineGeometricCurrent)
theorem geometry_divergence_family_at (e : Eigen) (K : Set Q) (M L U P B : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) :
    ∃ R C T : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ 0 ≤ T ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (q : Chart) (d₀ x : Point) (m w ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      let z := LowerMatrix.normalized ε ∘ state q ∘ F
      x ∈ A → -(1/2:ℝ) ≤ ε * ψ x → (∑ i, |lowerClockSlope t g x i|) ≤ 1/4 →
      0 < m → m ≤ w → w ≤ 1 → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      Smooth q p → z x ∈ K → (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y)) →
      SmallChange.Bounds q p ε P →
      |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 → w ^ low β * ‖jet β z x‖ ≤ U) →
      let S := plainSize q F ε N w x
      let W := entranceWordColumn q t d₀ g
      let E := ∑ α ∈ Hierarchy.positive N, w^(2*power α) *
        |totalDiv (affineGeometricCurrent q (W α) t d₀ g) x|
      E ≤ (R * m ^ (-(4:ℝ)/5) + C / ε^7 * m ^ (-(1:ℝ)/2) + T * ε * m ^ (-(3/10:ℝ))) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ (R*(2*H)^((1:ℝ)/10)*ε^5 + C*(2*H)^((2:ℝ)/5)*ε^13 +
          T*(2*H)^((3:ℝ)/5)*ε^31) * m ^ (-(9:ℝ)/10) * S^2 := by
  obtain ⟨R,hR,hr⟩ := geometry_source_family_at e K M L U N t Ξ A hN hU hK hΩ hTest
    ht hb hy hA
  obtain ⟨C,T,hC,hT,hh⟩ := geometry_background_family_at e K M L U P B N t Ξ A hN hU hK hΩ
    hTest ht hb hy hA
  refine ⟨R,C,T,hR,hC,hT,?_⟩
  intro ψ hmem h₀ hb₀
  have hψ := hmem.smooth
  intro q d₀ x m w ε g F p z hx hx₀ htilt hm hmw hw₁ hmin hJ he he₁ heq hq hk hreg hchange hda hLow S W E
  have hs := geometry_divergence_split q t d₀ ψ x ε w N (hm.trans_le hmw) ht hb hy hψ h₀ hb₀ hx₀ hq
  have hsrc := hr ψ hmem h₀ hb₀ q d₀ x m w ε hx hx₀ htilt hm hmw hw₁ hmin hJ he he₁ heq hq hk hreg hLow
  obtain ⟨hbg,hwin⟩ := hh ψ hmem h₀ hb₀ q d₀ x m w ε hx hx₀ hm hmw hw₁ hmin hJ he he₁ heq hq hk hchange hda hLow
  constructor
  · exact hs.trans ((add_le_add hsrc hbg).trans_eq (by rw [← add_mul,add_assoc]))
  · intro H hH hcap
    have hw := entrance_amplitude_window (S:=S) (R:=2*H) (β:=(4:ℝ)/5) (γ:=(9:ℝ)/10) 0 5
      hm he (by positivity) hR hcap (by norm_num) (by norm_num)
    rw [pow_zero,div_one,show (9:ℝ)/10 - 4/5 = 1/10 by norm_num,← neg_div,← neg_div] at hw
    exact hs.trans ((add_le_add (hsrc.trans hw) (hwin H hH hcap)).trans_eq
      (by rw [← add_mul,← add_mul,add_assoc]))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_divergence_family_at
