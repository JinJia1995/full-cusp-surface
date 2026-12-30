import MHDFourCusp.TiltedGeometryPaidGradient

/-! Select the geometric form constants on a compact set containing
all physical values with normalized state in K. This selection precedes
the choice of ε, including at zero amplitude in the compactification. -/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open scoped ContDiff

def geometryPhysicalRange (K : Set Q) : Set Q :=
  (fun p : ℝ × Q => SmallFrozen.scaleQ p.1 p.2) '' ((Icc 0 1) ×ˢ K)

theorem geometry_physical_mem {z : Q} {K : Set Q} {ε : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hk : LowerMatrix.normalized ε z ∈ K) :
    z ∈ geometryPhysicalRange K := by
  refine ⟨(ε,LowerMatrix.normalized ε z),⟨⟨he.le,he₁⟩,hk⟩,?_⟩
  simp only [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_inv_smul₀ he.ne']

theorem geometry_physical_constants (e : Eigen) (K : Set Q) (D : ℝ)
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hΩ : ∀ z ∈ K, z.1 ∈ Ω) :
    ∃ P L : ℝ, 0 ≤ P ∧ 0 ≤ L ∧
      StripNorm.GeoRange (symbols e) (geometryPhysicalRange K) D P ∧
      StripNorm.GeoFormCost (symbols e) Top.form (geometryPhysicalRange K) D P L := by
  have hc : Continuous (fun p : ℝ × Q => SmallFrozen.scaleQ p.1 p.2) :=
    continuous_snd.fst.prodMk
      (continuous_snd.snd.fst.prodMk (continuous_fst.smul continuous_snd.snd.snd))
  have hC : IsCompact (geometryPhysicalRange K) := (isCompact_Icc.prod hK).image hc
  have hreg : ∀ z ∈ geometryPhysicalRange K, (symbols e).RegularAt z := by
    rintro _ ⟨⟨ε,z⟩,⟨_,hz⟩,rfl⟩
    have h := hr z hz
    exact ⟨h.R,h.Λ,h.M,h.D⟩
  have hmet : ∀ z ∈ geometryPhysicalRange K, ContDiffAt ℝ 1 Top.form z := by
    rintro _ ⟨⟨ε,z⟩,⟨_,hz⟩,rfl⟩
    exact ((metric_smooth (hΩ z hz)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp
      (SmallFrozen.scaleQ ε z) contDiffAt_fst
  obtain ⟨P,hp,hP⟩ := StripNorm.geoRange_exists hC hreg D
  obtain ⟨L,hl,hL⟩ := StripNorm.geoFormCost_exists hC hreg hmet D P hp
  exact ⟨P,L,hp,hl,hP,hL⟩

theorem geometry_slope_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {A : Set Point}
    (hA : IsCompact A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ψ, Ξ.Mem ψ → ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ A,
      ∀ i, |t x * D (dy i) (lowerLapse ψ ε) x| ≤ L := by
  choose G hG ha using fun i : Axis => (Ξ.slope t i).bound hA
  refine ⟨∑ i, G i,Finset.sum_nonneg (fun i _ => hG i),?_⟩
  intro ψ hmem ε he he₁ x hx i
  have hi : |t x * D (dy i) ψ x| ≤ G i := ha i _ (hmem.slope t i) x hx
  rw [lowerLapse_derivative ψ ε x _ (hmem.smooth.differentiable (by simp) x),
    mul_left_comm,abs_mul,abs_of_nonneg he]
  exact (mul_le_of_le_one_left (abs_nonneg _) he₁).trans
    (hi.trans (Finset.single_le_sum (f := G) (fun j _ => hG j) (Finset.mem_univ i)))

theorem geometry_slope_compact (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {A : Set Point}
    (hA : IsCompact A) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ A,
      ∀ i, |t x * D (dy i) (lowerLapse ψ ε) x| ≤ L := by
  obtain ⟨L,hL,h⟩ := geometry_slope_family t (.fixed ψ hψ) hA
  exact ⟨L,hL,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometry_slope_family
