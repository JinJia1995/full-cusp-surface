import MHDFourCusp.GeneralSlabData
import MHDFourCusp.GeneralSlabMaximal

/-!
# A common, growing three-dimensional slab for general plane profiles

Given a compact family of profiles, a regularity order m and a small
state neighborhood, the condition T^(m+6) ε < δ suffices for every
admissible background and every smooth solenoidal perturbation with
Sobolev norm at most ε^P. No support restriction is imposed on the
perturbation. The constants do not depend on T, ε, the magnetic field,
the member of the family, or the higher Sobolev exponents.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open PressureEnergy (Space)
open CartesianEnergy (SmallData)
open scoped ContDiff

namespace Slab

def Safe (r : ℝ) : Prop := ∀ b ∈ fields, Metric.closedBall (background b) r ⊆ zone

theorem Safe.shrink {r s : ℝ} (h : Safe r) (le : s ≤ r) : Safe s :=
  fun b hb => (Metric.closedBall_subset_closedBall le).trans (h b hb)

theorem safe_exists : ∃ r > (0:ℝ), Safe r := by
  obtain ⟨r,hr,_,_,h⟩ := uniform_zone
  exact ⟨r,hr,h⟩

theorem Safe.cone {b r : ℝ} (h : Safe r) (hb : b ∈ fields) :
    Cauchy.Neighborhood (Metric.ball (background b) r) ∧
    ∀ g : Cauchy.Datum,
      SpeedBound (Cauchy.problem (Metric.ball (background b) r) g) metric
        (Metric.ball (background b) r) (7/4) := by
  have hz : Metric.ball (background b) r ⊆ zone := Metric.ball_subset_closedBall.trans (h b hb)
  have hs : Metric.ball (background b) r ⊆ oblique := fun _ hu => (hz hu).1
  have speed (g : Cauchy.Datum) :=
    ConeSpeed.common_bound (M := 7/4) hs (fun _ hu => (hz hu).2.1) g
  exact ⟨⟨Metric.isOpen_ball,hs,fun g _ hu _ hw =>
    ConeSpeed.propagation_bound Metric.isOpen_ball hs (by norm_num : (1:ℝ) ≤ 7/4)
      (speed g) hu hw⟩,speed⟩

theorem Uniform.shorten {g : Cauchy.Datum} {b r T σ C S : ℝ} {m : ℕ}
    (h : Uniform g b r T σ C m) (hs : S ≤ T) : Uniform g b r S σ C m := by
  intro W op press sub
  obtain ⟨d,hd,dom,phys,live,germ⟩ := h W op press sub
  have incl : Cauchy.under (fun _ _ => S) ⊆ Cauchy.under (fun _ _ => T) :=
    fun _ hp => ⟨hp.1,lt_of_lt_of_le hp.2 hs⟩
  exact ⟨d,hd,dom,phys,incl.trans live,fun p hp => germ p (incl hp)⟩

end Slab

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] {φ : I → ℝ → State} {D r : ℝ}

theorem scaled_slab (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (m : ℕ) (hm : 1 ≤ m)
    (hr : 0 < r) (safe : Slab.Safe r) :
    ∃ A ≥ (10:ℝ), ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ),
    ∀ T ≥ (1:ℝ), ∀ ε ∈ Ioc (0:ℝ) 1, T^(m+6)*ε < δ →
    ∀ b ∈ fields, ∀ p : I, ∀ N P : ℕ, m+9 ≤ N → 1 ≤ P →
    ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ →
      SmallData N P ε ξ → (∀ x, Divergence.datumDiv ξ x = 0) →
      Slab.Uniform (cauchyDatum b (φ p) ε ξ) b r T (A*T) C m := by
  obtain ⟨ρ,hρ,C,hC,operator⟩ := Slab.unit_patch m hm hr
  obtain ⟨δ,hδ,initial⟩ := dilated_data h hf hs (m+6)
    (lt_min (half_pos hr) (by norm_num : (0:ℝ) < 1/16))
  let A := max 10 ρ⁻¹
  have hA : 10 ≤ A := le_max_left _ _
  have pos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine ⟨A,hA,C,hC,δ/A^(m+6),by positivity,?_⟩
  intro T hT ε he price b hb p N P hN hP ξ hξ hp mass div
  have ht := zero_lt_one.trans_le hT
  have large : 10*T ≤ A*T := mul_le_mul_of_nonneg_right hA ht.le
  have wide : 2*T+2 < A*T/2 := by linarith only [large,hT]
  have scale : 1 ≤ A*T := by linarith only [large,hT]
  have time : T ≤ A*T*ρ := by
    have le := mul_le_mul_of_nonneg_right (show ρ⁻¹ ≤ A from le_max_right _ _) ht.le
    rw [← div_le_iff₀ hρ,div_eq_inv_mul]
    exact le
  have cost : (A*T)^(m+6)*ε < δ := by
    rw [mul_pow,mul_assoc,mul_comm]
    exact (lt_div_iff₀ (pow_pos pos _)).mp price
  obtain ⟨V,patch,shift⟩ := Slab.disks (zero_lt_one.trans_le scale) time (operator b hb)
    (datum_smooth (h p) b ε hξ)
    (initial _ scale ε he cost p b N P (by omega) hP ξ hξ hp mass)
  obtain ⟨hood,speed⟩ := safe.cone hb
  obtain ⟨sol,fee⟩ := Slab.glue hood (speed _) ht wide (datum_periodic hp b _ ε) patch shift
  have hd (x : Space) : Divergence.datumDiv (MaterialPath.datum (cauchyDatum b (φ p) ε ξ)) x = 0 := by
    rw [cauchyDatum,CartesianEnergy.unwrap,divergence (h p) b ε (hξ.differentiable (by simp) x)]
    exact div x
  exact Slab.maximal hood (Metric.ball_subset_closedBall.trans (safe b hb)) hd ht sol fee

/-- The time and the order can be prescribed before the amplitude.
The same threshold works for every point of the compact family. -/
theorem prescribed_slab (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ r > (0:ℝ), Slab.Safe r ∧
    ∀ m : ℕ, 1 ≤ m → ∃ A ≥ (10:ℝ), ∃ C ≥ (0:ℝ), ∀ T > (0:ℝ),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ fields, ∀ p : I, ∀ N P : ℕ, m+9 ≤ N → 1 ≤ P →
    ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ →
      SmallData N P ε ξ → (∀ x, Divergence.datumDiv ξ x = 0) →
      Slab.Uniform (cauchyDatum b (φ p) ε ξ) b r T (A*max 1 T) C m := by
  obtain ⟨r,hr,safe⟩ := Slab.safe_exists
  refine ⟨r,hr,safe,?_⟩
  intro m hm
  obtain ⟨A,hA,C,hC,δ,hδ,get⟩ := scaled_slab h hf hs m hm hr safe
  refine ⟨A,hA,C,hC,?_⟩
  intro T _
  have near : ∀ᶠ ε in 𝓝 (0:ℝ), (max 1 T)^(m+6)*ε < δ :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one] with
    ε low he b hb p N P hN hP ξ hξ hp mass div
  exact (get _ (le_max_left _ T) ε he low b hb p N P hN hP ξ hξ hp mass div).shorten (le_max_right _ _)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Slab.safe_exists
#print axioms MHDFourCusp.MHD.General.scaled_slab
#print axioms MHDFourCusp.MHD.General.prescribed_slab
