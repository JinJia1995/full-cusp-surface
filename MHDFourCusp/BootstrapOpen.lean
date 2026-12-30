import MHDFourCusp.StrongBootstrap
import MHDFourCusp.PlaneFlow

/-!
# First failure of the plane bootstrap on a regular subgraph

For a fixed target z we use the closed backward cone with tip z, cut
at the entry time r. It is compact, and it contains the entire earlier
cone of each of its points. There is no compact support assumption in
this argument, and the region need not be closed at its upper graph.

Use strict tests in each closed strip and in the closed exterior. At a
wall the point must pass both tests. This convention lets us use ordinary
ambient continuity even at a point which has just entered a new chart.
-/
set_option autoImplicit false

namespace MHDFourCusp.Bootstrap
open Set Filter Topology Wall MHD WeakEstimate
open scoped ContDiff
noncomputable section

abbrev Charts := Family → Point → ℝ

def q (α : Charts) (i : Family) (z : Point) : Point := (z.1, α i z)

def Exterior (α : Charts) (A : ℝ) (z : Point) := ∀ i, A ≤ |α i z|

def W (U : Profile) (X α : Charts) (i j : Family) (m : ℕ) (z : Point) :=
  chartTime (w mhd j U ∘ Interaction.graph (X i)) m (q α i z)

def J (X α : Charts) (i : Family) (z : Point) := Interaction.spacing (X i) (q α i z)

def amp (U : Profile) (X α : Charts) (i : Family) (z : Point) :=
  PlaneEquations.amplitude i U (X i) (q α i z)

structure Strip (U : Profile) (X α : Charts) (N p : ℕ) (B ε : ℝ)
    (i : Family) (z : Point) : Prop where
  spacing : |J X α i z| < B
  wave : |amp U X α i z| < B*ε
  weak : ∀ j, j ≠ i → ∀ m ≤ N, |W U X α i j m z| < B*ε^p

structure Strict (U : Profile) (X α : Charts) (N p : ℕ) (R A B ε : ℝ) (z : Point) : Prop where
  state : U z ∈ Metric.ball rest R
  outside : Exterior α A z → ∀ j m, m ≤ N → |spatial mhd j m U z| < B*ε^p
  inside : ∀ i, |α i z| ≤ A → Strip U X α N p B ε i z

/-- Local chart facts required for continuity. Only the forward chart
must be differentiated when changing derivatives. -/
structure SmoothAt (U : Profile) (X α : Charts) (z : Point) : Prop where
  regular : Regular mhd U z
  inverse : ∀ i, ContinuousAt (α i) z
  forward : ∀ i, ContDiffAt ℝ ∞ (X i) (q α i z)
  point : ∀ i, Interaction.graph (X i) (q α i z) = z

variable {U : Profile} {X α : Charts} {i : Family} {z : Point}
variable {N p : ℕ} {R A B ε : ℝ}

theorem Strip.raw (h : Strip U X α N p B ε i z) :
    RawStrip i U (X i) (q α i z) N p B ε :=
  ⟨h.spacing.le,h.wave.le,fun j hj m hm => (h.weak j hj m hm).le⟩

namespace SmoothAt
variable (h : SmoothAt U X α z)
include h

theorem label (i) : ContinuousAt (q α i) z :=
  continuousAt_fst.prodMk (h.inverse i)

theorem spacing (i) : ContinuousAt (J X α i) z := by
  have hs : ContDiffAt ℝ ∞ (Interaction.spacing (X i)) (q α i z) :=
    ((h.forward i).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact hs.continuousAt.comp (h.label i)

theorem chart_wave (i j) :
    ContDiffAt ℝ ∞ (w mhd j U ∘ Interaction.graph (X i)) (q α i z) := by
  have hw : ContDiffAt ℝ ∞ (w mhd j U) (Interaction.graph (X i) (q α i z)) := by
    rw [h.point i]
    exact smooth_w mhd j h.regular
  exact hw.comp _ (contDiffAt_fst.prodMk (h.forward i))

theorem amplitude (i) : ContinuousAt (amp U X α i) z :=
  (h.spacing i).mul ((h.chart_wave i i).continuousAt.comp (h.label i))

theorem weak (i j m) : ContinuousAt (W U X α i j m) z := by
  unfold W
  simp only [chart_time]
  exact (Commuted.T_smooth _ (h.chart_wave i j)).continuousAt.comp (h.label i)

theorem strip (hs : Strip U X α N p B ε i z) :
    ∀ᶠ y in 𝓝 z, Strip U X α N p B ε i y := by
  have hw : ∀ᶠ y in 𝓝 z, ∀ j, j ≠ i → ∀ m ≤ N, |W U X α i j m y| < B*ε^p := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
    refine (eventually_all_finite (finite_Iic N)).mpr fun m hm => ?_
    exact (h.weak i j m).abs.eventually_lt continuousAt_const (hs.weak j hj m hm)
  filter_upwards [(h.spacing i).abs.eventually_lt continuousAt_const hs.spacing,
    (h.amplitude i).abs.eventually_lt continuousAt_const hs.wave,hw] with y hj hv hw'
  exact ⟨hj,hv,hw'⟩

/-- A strict estimate persists in each chart containing the point.
A chart not containing the point is absent on an entire neighbourhood. -/
theorem neighborhood (good : Strict U X α N p R A B ε z) :
    ∀ᶠ y in 𝓝 z, Strict U X α N p R A B ε y := by
  have h₁ : ∀ᶠ y in 𝓝 z, Exterior α A y →
      ∀ j m, m ≤ N → |spatial mhd j m U y| < B*ε^p := by
    by_cases he : Exterior α A z
    · have hw : ∀ᶠ y in 𝓝 z, ∀ j m, m ≤ N → |spatial mhd j m U y| < B*ε^p := by
        refine eventually_all.mpr fun j => (eventually_all_finite (finite_Iic N)).mpr
          fun m hm => ?_
        exact (smooth_spatial mhd j m h.regular).continuousAt.abs.eventually_lt
          continuousAt_const (good.outside he j m hm)
      exact hw.mono fun _ h' _ => h'
    · unfold Exterior at he
      push_neg at he
      obtain ⟨i,hi⟩ := he
      filter_upwards [(h.inverse i).abs.eventually_lt continuousAt_const hi] with y hy ext
      exact (not_le_of_gt hy (ext i)).elim
  have h₂ : ∀ᶠ y in 𝓝 z, ∀ i, |α i y| ≤ A → Strip U X α N p B ε i y := by
    refine eventually_all.mpr fun i => ?_
    rcases le_or_gt |α i z| A with hi|hi
    · exact (h.strip (good.inside i hi)).mono fun _ h' _ => h'
    · filter_upwards [continuousAt_const.eventually_lt (h.inverse i).abs hi] with y hy hl
      exact (not_le_of_gt hy hl).elim
  filter_upwards [h.regular.smooth.continuousAt.eventually
    (Metric.isOpen_ball.eventually_mem good.state),h₁,h₂] with y hy ho hi
  exact ⟨hy,ho,hi⟩

end SmoothAt

/-- Localizing to the backward cone makes the point of earliest failure
attainable without a compactness condition on the whole regular graph. -/
def past (r : ℝ) (z : Point) := PlaneFlow.cone z ∩ {w : Point | r ≤ w.1}

variable {r : ℝ} {y x : Point}

theorem compact_past (r : ℝ) (z : Point) : IsCompact (past r z) :=
  (PlaneFlow.compact_cone z).inter_right (isClosed_le continuous_const continuous_fst)

theorem tip (hr : 0 ≤ r) (hz : r ≤ z.1) : z ∈ past r z := by
  refine ⟨⟨⟨hr.trans hz,le_rfl⟩,?_⟩,hz⟩
  simp

theorem past_subset (hy : y ∈ past r z) : past r y ⊆ past r z := by
  intro x hx
  refine ⟨⟨⟨hx.1.1.1,hx.1.1.2.trans hy.1.1.2⟩,?_⟩,hx.2⟩
  exact (abs_sub_le x.2 y.2 z.2).trans
    ((add_le_add hx.1.2 hy.1.2).trans_eq (by ring))

/-- The induction step may use every strictly earlier point of the
truncated cone. In particular it may switch families at earlier walls.
No point of the current time slice is among the induction hypotheses. -/
theorem cone_induction (hr : 0 ≤ r) (hz : r ≤ z.1) (P : Point → Prop)
    (openAt : ∀ y ∈ past r z, P y → ∀ᶠ x in 𝓝 y, P x)
    (step : ∀ y ∈ past r z, (∀ x ∈ past r y, x.1 < y.1 → P x) → P y) :
    P z := by
  let bad := past r z \ interior {y | P y}
  by_contra fail
  have hne : bad.Nonempty := ⟨z,tip hr hz,fun h => fail (interior_subset h)⟩
  obtain ⟨y,hy,hmin⟩ := ((compact_past r z).diff isOpen_interior).exists_isMinOn
    hne continuous_fst.continuousOn
  apply hy.2
  apply mem_interior_iff_mem_nhds.mpr
  apply openAt y hy.1
  apply step y hy.1
  intro x hx ht
  by_contra hn
  have hxb : x ∈ bad := ⟨past_subset hy.1 hx,fun h => hn (interior_subset h)⟩
  exact not_le_of_gt ht (hmin hxb)

theorem strict_induction (hr : 0 ≤ r) (hz : r ≤ z.1)
    (reg : ∀ y ∈ past r z, SmoothAt U X α y)
    (step : ∀ y ∈ past r z, (∀ x ∈ past r y, x.1 < y.1 → Strict U X α N p R A B ε x) →
      Strict U X α N p R A B ε y) :
    Strict U X α N p R A B ε z :=
  cone_induction hr hz _ (fun _ h => (reg _ h).neighborhood) step

end
end MHDFourCusp.Bootstrap
