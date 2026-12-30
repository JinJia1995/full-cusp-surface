import MHDFourCusp.GeneralGraphRegular
import MHDFourCusp.GeneralUnrestricted
import MHDFourCusp.PhysicalTrace

/-!
# Space-time derivatives for the regular graph restart

Use the reciprocal only in the strip at the point of evaluation.
The bound m may depend on ε. States are compared to their own
background, and the common compact tube is obtained from the data.
-/

set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background Entrance X α)
open PlaneFlow (Below)
open PlaneEquations (Point)
open Interaction (graph)
open Wall (mhd spatial)
open scoped ContDiff

theorem late_physical (N : ℕ) {B m : ℝ} (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ → ℝ) (U : Profile) (b : ℝ) (K : Set State)
      (z : Point) (p : ℕ) (A ε : ℝ), Background T U b K → Below T z →
      0 ≤ ε → ε ≤ 1 →
      (Bootstrap.Exterior (α U) A z → ∀ j k, k ≤ N → |spatial mhd j k U z| ≤ B*ε^p) →
      (∀ i, |α U i z| ≤ A → Mixed.Bounds i U (X U i) (Bootstrap.q (α U) i z) N p B ε) →
      (∀ i, |α U i z| ≤ A → m ≤ Bootstrap.J (X U) (α U) i z) →
      ∀ j k, k ≤ N → |spatial mhd j k U z| ≤ C := by
  obtain ⟨C,hc,h⟩ := Physical.Strip.uniform N hB hm
  refine ⟨B+C,add_nonneg hB hc,?_⟩
  intro T U b K z p A ε bg hz he hs outside inside low j k hk
  by_cases ho : Bootstrap.Exterior (α U) A z
  · exact (outside ho j k hk).trans
      ((mul_le_of_le_one_right hB (pow_le_one₀ he hs)).trans (le_add_of_nonneg_right hc))
  unfold Bootstrap.Exterior at ho
  push_neg at ho
  obtain ⟨i,hi⟩ := ho
  have heq : graph (X U i) (Bootstrap.q (α U) i z) = z := bg.event_end i hz
  have hr : Wall.Regular mhd U (graph (X U i) (Bootstrap.q (α U) i z)) := by
    rw [heq]
    exact Entry.regular bg hz
  have hx : Mixed.Local (X U i) (Bootstrap.q (α U) i z) :=
    ((bg.velocity i).travel hz).near.mono fun _ hv => hv.smooth
  let s : Physical.Strip N B m :=
    ⟨i,U,X U i,Bootstrap.q (α U) i z,ε,p,he,hs,hx,hr,low i hi.le,inside i hi.le⟩
  have hb := h s j k hk
  change |spatial mhd j k U (graph (X U i) (Bootstrap.q (α U) i z))| ≤ C at hb
  rw [heq] at hb
  exact hb.trans (le_add_of_nonneg_left hB)

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ L : ℝ}

theorem graph_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0) (N : ℕ)
    (ha : R*17 < A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∃ K : Set State, IsCompact K ∧ K ⊆ zone ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ m > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧
        ∀ p T U, Patch (b p) (φ p) ε T U →
        ∀ z, Below T z → z.1 ≤ L/ε →
          (τ ≤ z.1 → ∀ i, |α U i z| ≤ A → m ≤ Bootstrap.J (X U) (α U) i z) →
          U z ∈ K ∧ ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ C := by
  obtain ⟨r,hR,hk,_,hz,hK⟩ := convex_tube
  let K := Metric.cthickening r (background '' fields)
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  have ha' : R * Entry.radius (1/2) 3 < A := by norm_num [Entry.radius]; exact ha
  have e : Entrance K τ A (1/2) := ⟨zone_gap hz,by linarith only [hr,ha],by norm_num,
    by linarith only [ht]⟩
  have cap' := capped_background hb hc h hf hr hs hk hz hR hK hl
  obtain ⟨M,_,_,_,win⟩ := windows hb hc h hf hs N hk ho e.time_pos
  obtain ⟨B,hB,late⟩ := regional_mixed hb hc h hf hr hs N (by decide : 2 ≤ 3) hk hz e ha' hl
  refine ⟨K,hk,hz,?_⟩
  filter_upwards [cap',win,late] with ε capB hw long
  intro m hm
  obtain ⟨C,hC,waves⟩ := late_physical N hB.le hm
  obtain ⟨D,hD,bound⟩ := Physical.state_derivatives N hk ho (add_nonneg zero_le_one hC)
  refine ⟨D,hD,?_⟩
  rintro p T U ⟨slope,positive,h₀,sol,smooth⟩ z below len low
  obtain ⟨bg,ok,sub⟩ := capB p T U slope positive h₀ sol smooth
  have hy := sub z below len
  have st := bg.states _ hy
  have early := hw p _ U bg ok h₀
  refine ⟨st,bound U z (Entry.regular bg hy) st ?_⟩
  intro j k h₁
  rcases le_total z.1 τ with he|he
  · exact (early.all hy he j k h₁).trans (early.unit.trans (le_add_of_nonneg_right hC))
  have hh := long p _ U bg ok h₀ z hy he ((sub_le_self z.1 e.time_pos.le).trans len)
  exact (waves _ U _ _ _ 3 A ε bg hy early.pos.le early.small hh.2.1
    (fun i hi => (hh.2.2.2 i hi).2) (low he) j k h₁).trans (le_add_of_nonneg_left zero_le_one)

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.graph_jets
