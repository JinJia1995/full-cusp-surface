import MHDFourCusp.MixedEntry

/-!
# The uniform estimates on the separated strips

The inputs are the common regular MHD solution, the physical Cauchy
datum and the geometric constants. All estimates at the entry section
are proved from this datum. Constants are fixed before the choice of
the upper graph, of the particular solution and of the amplitude.

The result applies equally at a wall, where both the exterior
derivatives and the chart derivatives are controlled.
-/
set_option autoImplicit false
namespace MHDFourCusp.Mixed
open Set Filter Topology MHD MHD.PlaneEquations
open PlaneFlow (Below)
open PlaneRays (Background Entrance X α event)
open scoped ContDiff
noncomputable section

/-- `ip:uniform-form` at one physical point. The mixed orders are
specified by `Bounds`, with all seven rows given by `Row.scale`. -/
structure Uniform (U : Field) (N p : ℕ) (A ε C : ℝ) (z : Point) : Prop where
  state : ‖U z - rest‖ ≤ C*ε
  exterior : Bootstrap.Exterior (α U) A z → ∀ j m, m ≤ N →
    |Wall.spatial Wall.mhd j m U z| ≤ C*ε^p
  strip : ∀ i, |α U i z| ≤ A →
    Bounds i U (X U i) (Bootstrap.q (α U) i z) N p C ε
  positive : ∀ i, 0 < Bootstrap.J (X U) (α U) i z

variable {K : Set State} {τ A δ L : ℝ} {p : ℕ}

/-- The full mixed estimates follow on any regular subgraph from
the shared initial profile. The time condition is local to the target
point. In particular a uniform horizontal slab is unnecessary. -/
theorem from_data (N : ℕ) (hp : 2 ≤ p) (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ p < A) (hl : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K →
      Entry.Datum T U ε → ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
        Uniform U N p A ε C z := by
  have hp' : 1 ≤ p := le_trans (by decide) hp
  obtain ⟨I,hi,entry⟩ := Entry.from_data N hp' hc ho e ha
  obtain ⟨I₁,hi₁,labels⟩ := label_entry N hc ho e.time_pos
  obtain ⟨R,G,_,hR,_,hN⟩ := Bootstrap.regional_bootstrap
  let B := max 0 (StrongEstimate.baseline N I G L) + 1
  have hb : 0 < B := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨H,D,ε₀,_,_,he,est⟩ := hN N I L A δ hi.le hl e.width e.pos B
    ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨M,_,bound⟩ := along N (isCompact_closedBall rest R) hR hb.le hi₁ hl
  let C := max B (max (StrongEstimate.stateCost G I B L A δ) M)
  refine ⟨C,hb.trans_le (le_max_left _ _),?_⟩
  filter_upwards [entry,labels,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε hin hlab hε hε₀ hs T U b bg data z hz hτ hL
  have pos : 0 < ε := hε
  have good := est p ε b τ T K U Entry.slope hp pos hε₀ bg e (hin T U b bg data)
  have h := good z hz hτ hL
  refine ⟨h.stateBound.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) pos.le),?_,?_,h.positive⟩
  · intro ext j m hm
    exact (h.outside ext j m hm).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg pos.le _))
  · intro i hstrip
    have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left e.time_pos.le
    have prior (y) (hy : y ∈ Icc τ z.1) := good _ (bg.event_below i hz (sub hy)) hy.1
      ((sub_le_sub_right hy.2 τ).trans hL)
    have hq (y) (hy : y ∈ Icc τ z.1) :
        |α U i (event U i z y)| ≤ A := by rwa [bg.own_label i hz (sub hy)]
    have hstrip' := bound i T b U K z p ε τ bg hz e.time_pos.le hτ hL hp' pos
      (le_of_lt hs)
      (fun y hy => Metric.ball_subset_closedBall (prior y hy).state)
      (fun y hy => ((prior y hy).inside i (hq y hy)).raw)
      (hlab T U b bg data z hz hτ i)
    exact hstrip'.mono pos.le ((le_max_right _ _).trans (le_max_right _ _))

end
end MHDFourCusp.Mixed
