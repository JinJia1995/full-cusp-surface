import MHDFourCusp.TiltedGeometryPaidSum

/-! Coefficients and curls in the physical geometric divergence. We
retain the lapse factor from the actual change of variables. -/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative entranceWordColumn geometricCurlWork)
open Top.LowerMaterial
open scoped ContDiff

theorem geometry_metric_compact (K : Set Q)
    (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K, ‖Top.form z‖ ≤ A := by
  exact compact_value (f := Top.form) hK fun z hz =>
    (metric_smooth (hΩ z hz)).comp z contDiffAt_fst

theorem geometry_two_prices {C T Γ G m ε S H : ℝ}
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hΓ : 0 ≤ Γ) (hG : 0 ≤ G)
    (hm : 0 < m) (he : 0 < ε) (hH : 0 ≤ H) (hcap : m ≤ 2*H*ε^50) :
    (G*C / ε^7 * m ^ (-(1:ℝ)/2) + G*T*Γ * ε * m ^ (-(3/10:ℝ))) * S^2 ≤
      (G*C*(2*H)^((2:ℝ)/5)*ε^13 + G*T*Γ*(2*H)^((3:ℝ)/5)*ε^31) *
        m ^ (-(9:ℝ)/10) * S^2 := by
  have h₁ := entrance_amplitude_window (S:=S) (R:=2*H)
    (β:=(1:ℝ)/2) (γ:=(9:ℝ)/10) 7 13 hm he (by positivity) (mul_nonneg hG hc)
    hcap (by norm_num) (by norm_num)
  have h₂ := entrance_amplitude_window (S:=S) (R:=2*H)
    (β:=(3:ℝ)/10) (γ:=(9:ℝ)/10) 0 30 hm he (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg hG ht) hΓ) he.le)
    hcap (by norm_num) (by norm_num)
  rw [show (9:ℝ)/10 - 1/2 = 2/5 by norm_num,← neg_div,← neg_div] at h₁
  rw [pow_zero,div_one,show (9:ℝ)/10 - 3/10 = 3/5 by norm_num,show -((9:ℝ)/10) = -(9:ℝ)/10 by norm_num] at h₂
  rw [add_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem geometry_pair_sum (I : Finset Word) (X Y : Word → ℝ) (g m : ℝ)
    {G C T r Γ S ε : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (hg : |g| ≤ G)
    (hr : r ≤ ε*Γ)
    (hX : (∑ α ∈ I, m^(2*power α)*|X α|) ≤ C / ε^7 * m ^ (-(1:ℝ)/2) * S^2)
    (hY : (∑ α ∈ I, m^(2*power α)*|Y α|) ≤ T * r * m ^ (-(3/10:ℝ)) * S^2) :
    (∑ α ∈ I, m^(2*power α) * |g * (X α + Y α)|) ≤
      (G*C / ε^7 * m ^ (-(1:ℝ)/2) + G*T*Γ * ε * m ^ (-(3/10:ℝ))) * S^2 := by
  have hG := (abs_nonneg g).trans hg
  have hY' := hY.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hT)
      (Real.rpow_nonneg hm.le _)) (sq_nonneg S))
  calc
    _ ≤ G * ((∑ α ∈ I, m^(2*power α)*|X α|) + ∑ α ∈ I, m^(2*power α)*|Y α|) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      rw [abs_mul,← mul_add,mul_left_comm G]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hg (abs_add_le _ _) (abs_nonneg _) hG) (Real.rpow_nonneg hm.le _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hX hY') hG).trans_eq (by ring)

/-- All constants are fixed before the MHD chart, the spacing and
the amplitude. The only label curvature input is the usual square-root
bound for the first label derivative of J. -/
theorem geometry_background_family (e : Eigen) (K : Set Q) (M L U P B : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (q : Chart) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      x ∈ A → -(1/2 : ℝ) ≤ ε * ψ x →
      0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → Smooth q p →
      LowerMatrix.normalized ε (state q p) ∈ K →
      SmallChange.Bounds q p ε P →
      |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) →
      let S := pulledScaledSize q F ε N m x
      let W := entranceWordColumn q t d₀ g
      let E := ∑ α ∈ Hierarchy.positive N, m^(2*power α) *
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
  intro q d₀ x m ε g F p hx hx₀ hm hmin hJ he he₁ heq hq hk hchange hda hLow S W E
  obtain ⟨hg,hgi,hi,h₀',hb₀'⟩ := normal_curl_lapse_germs t ψ ε x hψ h₀ hb₀ hx₀
  have h₁ : 1/2 ≤ g x := by unfold g lowerLapse; linarith only [hx₀]
  have hmetric : ‖Top.A q p‖ ≤ a :=
    hA' (LowerMatrix.normalized ε (state q p)) hk
  have hkt := geometry_physical_mem he he₁ hk
  have hz := (normal_curl_regular q t d₀ g x ht hg hgi hi hq).2.1
  have hf := geometry_pulled_first q F x N m ε U hN he he₁ hz hLow
  have hd := geometry_native_first q t d₀ g x U Z ht hb hy (hg.differentiableAt (by simp))
    h₀'.self_of_nhds hb₀'.self_of_nhds h₁ hq hu hZ (hZ' ψ hmem ε he.le he₁ x hx) hf
  have hX := geometry_coefficient_total q t d₀ g x N m ε D P₁ L₁ B ht hi hq
    he he₁ heq hD hv hs hl hkt hd hJ hda hm hmin
  have hY := geometry_curl_total q t d₀ g x N m ε P a ht hb hy hg hgi hi h₀' hb₀'
    hq hm he he₁ hmin hJ hN heq hTest hk hchange hmetric
  have hh : E ≤ (G*C / ε^7 * m ^ (-(1:ℝ)/2) + G*T*Γ * ε * m ^ (-(3/10:ℝ))) * S^2 :=
    geometry_pair_sum (Hierarchy.positive N) (fun α => geometryCoefficient q (W α) p)
      (fun α => geometricCurlWork q (W α) p) (g x) m hm hT
      (hG ψ hmem ε he.le he₁ x hx).1 (hΓ' ψ hmem ε he.le he₁ x hx hx₀) hX hY
  exact ⟨hh,fun H hH hcap =>
    hh.trans (geometry_two_prices hC hT hΓ hG₀ hm he hH hcap)⟩

theorem geometry_background_uniform (e : Eigen) (K : Set Q) (M L U P B : ℝ) (N : ℕ)
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hA : IsCompact A) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧
    ∀ (q : Chart) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let p := F x
      x ∈ A → -(1/2 : ℝ) ≤ ε * ψ x →
      0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → Smooth q p →
      LowerMatrix.normalized ε (state q p) ∈ K →
      SmallChange.Bounds q p ε P →
      |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p) →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) →
      let S := pulledScaledSize q F ε N m x
      let W := entranceWordColumn q t d₀ g
      let E := ∑ α ∈ Hierarchy.positive N, m^(2*power α) *
        |g x * (geometryCoefficient q (W α) p + geometricCurlWork q (W α) p)|
      E ≤ (C / ε^7 * m ^ (-(1:ℝ)/2) + T * ε * m ^ (-(3/10:ℝ))) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ (C*(2*H)^((2:ℝ)/5)*ε^13 + T*(2*H)^((3:ℝ)/5)*ε^31) *
          m ^ (-(9:ℝ)/10) * S^2 := by
  obtain ⟨C,T,hC,hT,h⟩ := geometry_background_family e K M L U P B N t (.fixed ψ hψ) A
    hN hU hK hΩ hTest ht hb hy hA
  exact ⟨C,T,hC,hT,h ψ (ClockProfiles.fixed_mem ψ hψ) h₀ hb₀⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_background_family
