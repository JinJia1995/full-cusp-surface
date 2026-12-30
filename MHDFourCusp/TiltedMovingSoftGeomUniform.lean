import MHDFourCusp.TiltedMovingSoftGeomCurl
import MHDFourCusp.TiltedGeometryPaidUniform

/-!
# A common geometric coefficient and curl budget for a compact clock family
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
private theorem geometry_pair_sum_at (I : Finset Word) (X Y : Word → ℝ) (g m w : ℝ)
    {G C T r Γ S ε : ℝ} (hm : 0 < m) (hmw : m ≤ w) (hr₀ : 0 ≤ r) (hT : 0 ≤ T) (hg : |g| ≤ G)
    (hr : r ≤ ε*Γ)
    (hX : (∑ α ∈ I, w^(2*power α)*|X α|) ≤ C / ε^7 * m ^ (-(1:ℝ)/2) * S^2)
    (hY : (∑ α ∈ I, w^(2*power α)*|Y α|) ≤ T * r * w ^ (-(3/10:ℝ)) * S^2) :
    (∑ α ∈ I, w^(2*power α) * |g * (X α + Y α)|) ≤
      (G*C / ε^7 * m ^ (-(1:ℝ)/2) + G*T*Γ * ε * m ^ (-(3/10:ℝ))) * S^2 := by
  have hG := (abs_nonneg g).trans hg
  have hY₀ := hY.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hmw
      (show (-(3/10:ℝ)) ≤ 0 by norm_num)) (mul_nonneg hT hr₀)) (sq_nonneg S))
  have hY' := hY₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hT)
      (Real.rpow_nonneg hm.le _)) (sq_nonneg S))
  calc
    _ ≤ G * ((∑ α ∈ I, w^(2*power α)*|X α|) + ∑ α ∈ I, w^(2*power α)*|Y α|) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      rw [abs_mul,← mul_add,mul_left_comm G]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hg (abs_add_le _ _) (abs_nonneg _) hG) (Real.rpow_nonneg (hm.le.trans hmw) _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hX hY') hG).trans_eq (by ring)

theorem geometry_background_family_at (e : Eigen) (K : Set Q) (M L U P B : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (q : Chart) (d₀ x : Point) (m w ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      x ∈ A → -(1/2 : ℝ) ≤ ε * ψ x →
      0 < m → m ≤ w → w ≤ 1 → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → Smooth q p →
      LowerMatrix.normalized ε (state q p) ∈ K →
      SmallChange.Bounds q p ε P →
      |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        w ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) →
      let S := plainSize q F ε N w x
      let W := entranceWordColumn q t d₀ g
      let E := ∑ α ∈ Hierarchy.positive N, w^(2*power α) *
        |g x * (geometryCoefficient q (W α) p + geometricCurlWork q (W α) p)|
      E ≤ (C / ε^7 * m ^ (-(1:ℝ)/2) + T * ε * m ^ (-(3/10:ℝ))) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ (C*(2*H)^((2:ℝ)/5)*ε^13 + T*(2*H)^((3:ℝ)/5)*ε^31) *
          m ^ (-(9:ℝ)/10) * S^2 := by
  obtain ⟨a,ha,hA'⟩ := geometry_metric_compact K hK hΩ
  obtain ⟨R,hR,hG⟩ := primal_profile_family Ξ N hA
  obtain ⟨Γ,hΓ,hΓ'⟩ := normal_curl_clock_family t Ξ N hN hA
  obtain ⟨Z,hZ,hZ'⟩ := geometry_slope_family t Ξ hA
  let D := (2+2*Z)*U
  have hu := zero_le_one.trans hU
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨P₁,L₁,hp,hl,hv,hs⟩ :=
    geometry_physical_constants e K D hK hTest.regular hΩ
  let C := Hierarchy.geoCost P₁ L₁ B
  let T := ((Hierarchy.positive N).card : ℝ) * geometryCurlPrice N P a M L
  let G := 1 + R
  have hC : 0 ≤ C := GeometryCost.multiplier_nonneg _ hp hl (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := by unfold T geometryCurlPrice; positivity
  have hG₀ : 0 ≤ G := by unfold G; positivity
  refine ⟨G*C,G*T*Γ,by positivity,by positivity,?_⟩
  intro ψ hmem h₀ hb₀
  have hψ := hmem.smooth
  intro q d₀ x m w ε g F p hx hx₀ hm hmw hw₁ hmin hJ he he₁ heq hq hk hchange hda hLow S W E
  obtain ⟨hg,hgi,hi,h₀',hb₀'⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hx₀
  have h₁ : 1/2 ≤ g x := by unfold g lowerLapse; linarith only [hx₀]
  have hmetric : ‖Top.A q p‖ ≤ a :=
    hA' (LowerMatrix.normalized ε (state q p)) hk
  have hkt := geometry_physical_mem he he₁ hk
  have hz := (normal_curl_regular q t d₀ g x ht hg hgi hi hq).2.1
  have hf := geometry_pulled_first q F x N w ε U hN he he₁ hz hLow
  have hd := geometry_native_first q t d₀ g x U Z ht hb hy (hg.differentiableAt (by simp))
    h₀'.self_of_nhds hb₀'.self_of_nhds h₁ hq hu hZ (hZ' ψ hmem ε he.le he₁ x hx) hf
  have hX := geometry_coefficient_total_at q t d₀ g x N m w ε D P₁ L₁ B ht hi hq
    he he₁ heq hD hv hs hl hkt hd hJ hda (hm.trans_le hmw) hm hmin
  have hY := geometry_curl_total_at q t d₀ g x N w ε P a ht hb hy hg hgi hi h₀' hb₀'
    hq (hm.trans_le hmw) he he₁ hw₁ (hm.le.trans hmin) hJ hN heq hTest hk hchange hmetric
  have hh : E ≤ (G*C / ε^7 * m ^ (-(1:ℝ)/2) + G*T*Γ * ε * m ^ (-(3/10:ℝ))) * S^2 :=
    geometry_pair_sum_at (Hierarchy.positive N) (fun α => geometryCoefficient q (W α) p)
      (fun α => geometricCurlWork q (W α) p) (g x) m w hm hmw (normalClockSize_nonneg t g N x) hT
      (hG ψ hmem ε he.le he₁ x hx).1 (hΓ' ψ hmem ε he.le he₁ x hx hx₀) hX hY
  exact ⟨hh,fun H hH hcap =>
    hh.trans (geometry_two_prices hC hT hΓ hG₀ hm he hH hcap)⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_background_family_at
