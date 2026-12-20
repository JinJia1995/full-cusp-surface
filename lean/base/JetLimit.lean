import GlobalTube
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Local convergence of physical fields and their first derivatives

The pointwise limit gives one field even when the neighborhoods used
for convergence are chosen separately at each point. Uniform convergence
of the derivatives identifies the derivative of this field and allows
the evaluation points to move. At time zero we use only the values and
take neighborhoods relative to the closed half-space.
-/
namespace Cusp.StripNorm
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def limitField (U : ℕ → D → E) (x : D) : E := limUnder atTop (fun i => U i x)

def LocalJets (U : ℕ → D → E) (x : D) : Prop :=
  ∃ s : Set D, IsOpen s ∧ x ∈ s ∧
    (∀ᶠ i in atTop, ∀ y ∈ s, ContDiffAt ℝ ∞ (U i) y) ∧
    ∃ (V : D → E) (J : D → D →L[ℝ] E), TendstoUniformlyOn U V atTop s ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (U i)) J atTop s

def LocalValues (θ : D →L[ℝ] ℝ) (U : ℕ → D → E) (x : D) : Prop :=
  ∃ s ∈ 𝓝 x, ∃ V : D → E, TendstoUniformlyOn U V atTop (s ∩ {y | 0 ≤ θ y})

variable {θ : D →L[ℝ] ℝ} {U : ℕ → D → E} {x : D}

theorem LocalJets.regular (jets : LocalJets U x) :
    ContDiffAt ℝ 1 (limitField U) x ∧
    Tendsto (fun i => U i x) atTop (𝓝 (limitField U x)) ∧
    ∀ p : ℕ → D, Tendsto p atTop (𝓝 x) → ∀ d : D,
      Tendsto (fun i => fderiv ℝ (U i) (p i) d) atTop (𝓝 (fderiv ℝ (limitField U) x d)) := by
  obtain ⟨s,open_s,hx,smooth,V,J,values,jets⟩ := jets
  have point (y : D) (hy : y ∈ s) : Tendsto (fun i => U i y) atTop (𝓝 (limitField U y)) := by
    have h := values.tendsto_at hy
    rwa [limitField,h.limUnder_eq]
  have cont : ContinuousOn J s := by
    apply jets.continuousOn
    filter_upwards [smooth] with i hi
    exact fun y hy =>
      ((hi y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have deriv (y : D) (hy : y ∈ s) : HasFDerivAt (limitField U) (J y) y := by
    have near := open_s.mem_nhds hy
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      (jets.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr near))
      ?_ (eventually_of_mem near point)
    refine eventually_prod_iff.mpr ⟨_,smooth,fun z => z ∈ s,near,?_⟩
    intro i hi z hz
    exact ((hi z hz).differentiableAt (by simp)).hasFDerivAt
  refine ⟨contDiffAt_one_iff.mpr ⟨J,s,open_s.mem_nhds hx,cont,deriv⟩,point x hx,?_⟩
  intro p hp d
  have inside : Tendsto p atTop (𝓝[s] x) := by rwa [open_s.nhdsWithin_eq hx]
  have converge := jets.tendsto_comp (cont x hx) inside
  rw [(deriv x hx).fderiv]
  exact ((ContinuousLinearMap.apply ℝ E d).continuous.tendsto (J x)).comp converge

omit [NormedSpace ℝ E] in
theorem LocalValues.regular (h : LocalValues θ U x) (hx : 0 ≤ θ x)
    (sm : ∀ᶠ i in atTop, ContinuousAt (U i) x) :
    ContinuousWithinAt (limitField U) {y | 0 ≤ θ y} x ∧
    Tendsto (fun i => U i x) atTop (𝓝 (limitField U x)) := by
  obtain ⟨s,hs,V,values⟩ := h
  let S := {y | 0 ≤ θ y}
  have near : s ∩ S ∈ 𝓝[S] x := by rw [inter_comm]; exact inter_mem_nhdsWithin S hs
  constructor
  · refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hx ?_
    intro u hu
    obtain ⟨i,hi,close⟩ := (sm.and (values u hu)).exists
    refine ⟨s ∩ S,near,U i,hi.continuousWithinAt,?_⟩
    intro y hy
    rw [limitField,(values.tendsto_at hy).limUnder_eq]
    exact close y hy
  · have point := values.tendsto_at (show x ∈ s ∩ S from ⟨mem_of_mem_nhds hs,hx⟩)
    rwa [limitField,point.limUnder_eq]

end
end Cusp.StripNorm
