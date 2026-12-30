import MHDFourCusp.GeneralGraphNative
import MHDFourCusp.TiltedExtension

/-!
# Continuation in a common graph strip around any fixed background
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8700
noncomputable section
namespace MHDFourCusp.MHD.GraphStep.Centered
open Cusp FullShear PressureEnergy CartesianEnergy Set Filter Topology MeasureTheory
open Cauchy.Native (ax period pos)
open Divergence (Field SolvesAt dt)
open scoped ContDiff

variable {u₀ : State}
variable {R : ℝ → ℝ} {δ B r T : ℝ} {U V : Field} {g : Datum}
  {J : Set Aux} {K G : Set State} {F : Extended} {z : Point}

theorem step_encoded (a : Step u₀ J r T R g F) (hs : J ⊆ domain)
    (hz : |clock z - R (axis z)| < r) :
    Aug.pair (decode R F z) (deriv R (axis z)) = F (shift (-R) z) := by
  have ht : |clock (shift (-R) z)| < r := by
    rwa [shift_clock,Pi.neg_apply,← sub_eq_add_neg]
  have hb := step_frozen a hs ht
  rw [shift_axis] at hb
  exact Aug.state_ext rfl hb.symm

theorem step_band (a : Step u₀ J r T R g F) (hs : J ⊆ domain)
    (hR : ContDiff ℝ ∞ R) (hd : δ < r) : OnBand R δ J (decode R F) := by
  have u := step_solution a hs hR
  have ht (q) (hq : q ∈ band R δ) : |clock q - R (axis q)| < r := by
    rw [abs_of_nonneg hq.1]
    exact hq.2.trans_lt hd
  refine ⟨u.smooth,u.periods,?_,fun q hq => u.equation _ (ht q hq)⟩
  intro q hq
  rw [step_encoded a hs (ht q hq)]
  apply step_values a
  rw [shift_clock,Pi.neg_apply,← sub_eq_add_neg]
  exact (ht q hq).le

theorem uniform_unique (u₀ : State) (ho : IsOpen G) (hk : IsCompact K) (safe : Safe K) (sub : K ⊆ G)
    (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set Aux, IsCompact J ∧ J ⊆ tube G ∧
      ∀ (R : ℝ → ℝ) (g : Datum), ContDiff ℝ ∞ R → ContDiff ℝ ∞ g → Periods g →
      Bound u₀ K B R g → ∃ V, Solution (Aug.physical '' J) r R g V ∧
        ∀ δ : ℝ, δ < r → OnBand R δ J V ∧
          ∀ U, OnBand R δ domain U → SameTrace R U V → EqOn U V (band R δ) := by
  obtain ⟨r,hr,J,hj,hs,_,_,solve⟩ := native u₀ ho hk safe sub hB
  refine ⟨r,hr,J,hj,hs,?_⟩
  intro R g hR hg hp hb
  obtain ⟨F,hF⟩ := solve R g hR hg hp hb
  have adm := hs.trans inter_subset_left
  refine ⟨decode R F,step_solution hF adm hR,?_⟩
  intro δ hd
  have v := step_band hF adm hR hd
  exact ⟨v,fun _ u h => (forward_unique_one_compact hR hj adm v u (fun _ => (h _).symm)).symm⟩

theorem uniform_extension (u₀ : State) (ho : IsOpen G) (hk : IsCompact K) (safe : Safe K) (sub : K ⊆ G)
    (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set State, IsCompact J ∧ J ⊆ G ∧
      ∀ (R : ℝ → ℝ) (g : Datum), ContDiff ℝ ∞ R → ContDiff ℝ ∞ g → Periods g →
      Bound u₀ K B R g → ∃ V, Solution J r R g V ∧
        ∀ δ : ℝ, 0 < δ → δ < r → ∀ U, OnBand R δ domain U →
          (∀ x : Space, U (event (R (x 0)) x) = g x) →
          ∃ W : Field, ContDiff ℝ ∞ W ∧ periodic W ∧
            (∀ z, clock z ≤ R (axis z) + δ → W z = U z) ∧
            (∀ z, R (axis z) ≤ clock z → W z = V z) := by
  obtain ⟨r,hr,J,hj,hs,solve⟩ := uniform_unique u₀ ho hk safe sub hB
  refine ⟨r,hr,Aug.physical '' J,hj.image Aug.physical.continuous,
    image_subset_iff.mpr (fun _ ht => (hs ht).2),?_⟩
  intro R g hR hg hp hb
  obtain ⟨V,v,e⟩ := solve R g hR hg hp hb
  exact ⟨V,v,fun δ hδ hd _ u hu => extend hR hδ u (e δ hd).1 hj
    (hs.trans inter_subset_left) (fun x => (hu x).trans (v.trace x).symm)⟩

end MHDFourCusp.MHD.GraphStep.Centered
end
#print axioms MHDFourCusp.MHD.GraphStep.Centered.step_encoded
#print axioms MHDFourCusp.MHD.GraphStep.Centered.step_band
#print axioms MHDFourCusp.MHD.GraphStep.Centered.uniform_unique
#print axioms MHDFourCusp.MHD.GraphStep.Centered.uniform_extension
