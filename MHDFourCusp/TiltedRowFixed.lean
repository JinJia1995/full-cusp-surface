import MHDFourCusp.TiltedRowUniform
import MHDFourCusp.SmallChangeUniform

/-!
# Fixed constants for the physical coefficients

A normalized compact set also supplies the physical first variation
bound. Enlarge the residual coordinates by all factors from zero to
one. This leaves the state and the tilt unchanged, so the eigenvalue
remains simple. No lower bound on J enters the choice of constants.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen)
open Recovery.Product
open scoped ContDiff

def physicalRange (K : Set Q) : Set Q :=
  (fun p : Q × ℝ => SmallFrozen.scaleQ p.2 p.1) '' (K ×ˢ Icc 0 1)

def physicalDomain (W : Set Q) : Set Q :=
  ⋃ w : H, (fun z : Q => ((z.1,z.2.1,w) : Q)) ⁻¹' W

theorem physical_region {e : Eigen} {K W : Set Q}
    (reg : NormalRows.Region (symbols e) K W) :
    NormalRows.Region (symbols e) (physicalRange K) (physicalDomain W) where
  compact := (reg.compact.prod isCompact_Icc).image
    (continuous_fst.fst.prodMk
      (continuous_fst.snd.fst.prodMk (continuous_snd.smul continuous_fst.snd.snd)))
  domain := isOpen_iUnion fun w => reg.domain.preimage
    (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const))
  inside := by
    rintro z ⟨⟨v,s⟩,⟨hv,_⟩,rfl⟩
    exact mem_iUnion.mpr ⟨v.2.2,reg.inside hv⟩
  smooth := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    have h := reg.smooth (z.1,z.2.1,w) hw
    exact ⟨h.R,h.Λ,h.M,h.D⟩
  simple := by
    rintro z ⟨⟨v,s⟩,⟨hv,_⟩,rfl⟩
    exact reg.simple v hv

theorem physical_range_mem {K : Set Q} {ε : ℝ} {z : Q}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hz : LowerMatrix.normalized ε z ∈ K) :
    z ∈ physicalRange K := by
  refine ⟨(LowerMatrix.normalized ε z,ε),⟨hz,he.le,he₁⟩,?_⟩
  rcases z with ⟨v,k,w⟩
  simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']

structure RowCoefficients (e : Eigen) (K : Set Q) (N : ℕ)
    (D U G P A CF CO K₀ K₁ K₂ : ℝ) : Prop where
  physical : ∀ {q : Chart} {p : Point} {ε : ℝ}, 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    PressureWord.Smooth q p → LowerMatrix.normalized ε (state q p) ∈ K →
    q.J p ≤ 1 → SmallCoefficient.Low q p ε D → SmallChange.Bounds q p ε P
  metric : ∀ z ∈ K, ‖Top.form z‖ ≤ A
  composition : RowComposition e (N-1) K U CF CO
  first : ∀ (p : InterceptParam), p.1 ∈ K → 1/2 ≤ p.2.1 → p.2.1 ≤ G →
    (∑ i, |p.2.2 i|) ≤ 1/4 →
    ‖unitTilted e p‖ ≤ K₀ ∧ ‖fderiv ℝ (unitTilted e) p‖ ≤ K₁ ∧
      ‖fderiv ℝ (tiltedCoeff e) p‖ ≤ K₂

theorem row_coefficients {e : Eigen} {K W : Set Q} (N : ℕ) {D U : ℝ} (G : ℝ)
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 1 ≤ D) (hU : 1 ≤ U) :
    ∃ P A CF CO K₀ K₁ K₂, RowCoefficients e K N D U G P A CF CO K₀ K₁ K₂ := by
  have hr z hz := reg.smooth z (reg.inside hz)
  obtain ⟨P,_,hp⟩ := SmallChange.uniform (physical_region reg) hD
  obtain ⟨A,_,ha⟩ := compact_value (f := Top.form) reg.compact
    (fun z hz => (metric_smooth (hΩ z hz)).comp z contDiffAt_fst)
  obtain ⟨CF,CO,K₀,K₁,K₂,hc,_,_,_,hf⟩ :=
    row_uniform_constants e (N-1) U G reg.compact hr (zero_le_one.trans hU)
  refine ⟨P,A,CF,CO,K₀,K₁,K₂,?_,ha,hc,hf⟩
  intro q p ε he he₁ heq h hz hJ hlow
  exact hp he he₁ heq h (physical_range_mem he he₁ hz) hJ hlow

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.physical_region
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_coefficients
