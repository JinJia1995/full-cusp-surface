import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedMaterialMass
import MHDFourCusp.TiltedMaterialShrinkPacked
import MHDFourCusp.TiltedSpacingAxes
import MHDFourCusp.TiltedSpacingSigns

/-!
# Physical pressure jets on moving material prefixes

The fixed parent is used solely for a diameter bound. In particular it
carries no solution, minimum or energy hypothesis. The aperture Δ may be
chosen after the derivative order, because w.low needs only B₀ + 1.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology MeasureTheory
open LowerMaterial
open PressureEnergy (Box event)
open PressureRows (dy)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

theorem packed_eq_pulled (k : Cut) (ε m : ℝ) (x : Point) :
    MaterialShrink.packed Cartesian.e none (state k.q ∘ k.F) (k.q.J ∘ k.F)
      (pulledPositionJet k.q k.F) ε m k.N x =
      pulledScaledDensity k.q k.F ε k.N m x := rfl

/-- The abstract alphabet uses the Boolean equality induced by
DecidableEq. On Option (Fin 3), the native Boolean equality counts
the same time letters. -/
theorem shrink_low_eq (β : Word) : MaterialShrink.low none β = low β := by
  change max 0 (Weights.degree β.length (StripNorm.timeCount (none : Index) β) - 12) = _
  rw [Top.count_eq]
  rfl

section Spatial

variable {k : Cut} {b : Box} {ε ρ V : ℝ}

/-- Only the entrance data, with enough slack to absorb the unscaled
drift actually obtained by the mass estimate. -/
def EntryBend (k : Cut) (b : Box) (ε : ℝ) : Prop :=
  (∀ y : Cell b, ε^5 < jet [some 0,some 0] (k.q.J ∘ k.F) (event b.start y)) ∧
  ∃ l ∈ Icc (b.lo 0) (b.hi 0), ∀ y z : Cell b, y.val 0 = l →
    (z.val 0 = b.lo 0 ∨ z.val 0 = b.hi 0) →
    k.q.J (k.F (event b.start y)) + 2*ε^5 < k.q.J (k.F (event b.start z))

/-- One low label suffices. Only an entrance oscillation at that label
and a quadratic lower bound on the two walls are used. -/
theorem EntryBend.of_osc {Δ H c : ℝ} (he : 0 < ε)
    (fee : H*ε^47 + 3*ε < c*Δ^2)
    (lo : b.lo 0 = -(Δ*ε^2)) (hi : b.hi 0 = Δ*ε^2)
    (bend : ∀ y : Cell b, ε^5 < jet [some 0,some 0] (k.q.J ∘ k.F) (event b.start y))
    (floor : ∀ y : Cell b, c*(y.val 0)^2 ≤ k.q.J (k.F (event b.start y)))
    (low : ∃ z : Cell b, k.q.J (k.F (event b.start z)) ≤ H*ε^51)
    (osc : ∀ y z : Cell b, y.val 0 = z.val 0 →
      |k.q.J (k.F (event b.start y)) - k.q.J (k.F (event b.start z))| ≤ ε^5) :
    k.EntryBend b ε := by
  obtain ⟨x,hx⟩ := low
  refine ⟨bend,x.val 0,⟨x.property.1 0,x.property.2 0⟩,?_⟩
  intro y z hy hz
  have wall := floor z
  have eq : (z.val 0)^2 = (Δ*ε^2)^2 := by
    rcases hz with hz | hz
    · rw [hz,lo,neg_sq]
    · rw [hz,hi]
  rw [eq] at wall
  linarith only [wall,hx,(abs_le.mp (osc y x hy)).2,mul_lt_mul_of_pos_right fee (pow_pos he 4)]

/-- The test is run only *after* the mass estimate has supplied the
second jets on this whole slice. It has no access to a later slice. -/
def SpatialTest (k : Cut) (b : Box) (ε ρ V : ℝ) : Prop :=
  ∀ s ∈ Icc b.start b.stop, ContDiff ℝ ∞ k.g →
    (∀ y : Cell b, Smooth k.q (k.F (event s y))) →
    (∀ y : Cell b, ∀ i : Index, i ≠ none →
      ‖jet [i,i] (k.normalizedTrace ε) (event s y)‖ ≤ V) →
    (∀ y : Cell b, ∀ β : Word, β.length ≤ 2 →
      |jet β (k.q.J ∘ k.F) (event s y) - jet β (k.q.J ∘ k.F) (event b.start y)| ≤ ε^5) →
    ∀ y : Cell b, k.DirectionalJets (event s y) ρ V ∨ k.SegmentJets (event s y) ε ρ V

private theorem spatial_clock (hg : ContDiff ℝ ∞ k.g) : ContDiff ℝ ∞ k.F := by
  unfold F affineClock PressureRows.clockChange
  exact (contDiff_id.add ((k.t.contDiff.mul
    (hg.sub contDiff_const)).smul contDiff_const)).add contDiff_const

/-- A positive normal curvature and a low interior section are an
alternative to directly propagating the two wall signs. -/
theorem WallSigns.of_bend (hg : ContDiff ℝ ∞ k.g)
    (smooth : b.On (fun x => Smooth k.q (k.F x)))
    (bend : b.On (fun x => 0 < step (some 0) (step (some 0) (k.q.J ∘ k.F)) x))
    (section_low : ∀ s ∈ Icc b.start b.stop, ∃ l ∈ Icc (b.lo 0) (b.hi 0),
      ∀ y z : Cell b, y.val 0 = l → (z.val 0 = b.lo 0 ∨ z.val 0 = b.hi 0) →
        k.q.J (k.F (event s y)) < k.q.J (k.F (event s z))) :
    k.WallSigns b := by
  intro s hs
  obtain ⟨l,hl,sep⟩ := section_low s hs
  exact spacing_signs (s := s) (J := k.q.J ∘ k.F)
    (fun y => (step_smooth (smooth s hs y y.property).graph (some 0)).comp _
      (spatial_clock (k := k) hg).contDiffAt)
    (fun y => bend s hs y y.property) hl sep

/-- Closed-cell route: no hypothesis about a single exterior point. -/
theorem SpatialTest.of_geometry (hr : 0 < ρ) (hV : 0 < V)
    (lo : ∀ j : Fin 2, b.lo j.succ = 0) (up : ∀ j : Fin 2, b.hi j.succ = 2*Real.pi)
    (per : ∀ j : Fin 2, Function.Periodic k.q.Φ ((2*Real.pi) • dy j))
    (shift : ∀ (j : Fin 2) x, k.F (x + (2*Real.pi) • dy j) = k.F x + (2*Real.pi) • dy j)
    (geom : k.EntryBend b ε ∨ k.WallSigns b) : k.SpatialTest b ε ρ V := by
  intro s hs hg smooth two drift y
  have sides :
      (∀ z : Cell b, z.val 0 = b.lo 0 → step (some 0) (k.q.J ∘ k.F) (event s z) ≤ 0) ∧
      (∀ z : Cell b, z.val 0 = b.hi 0 → 0 ≤ step (some 0) (k.q.J ∘ k.F) (event s z)) := by
    rcases geom with ⟨bend,l,hl,sep⟩ | signs
    · refine spacing_signs (s := s) (J := k.q.J ∘ k.F)
        (fun z => (step_smooth (smooth z).graph (some 0)).comp _
          (spatial_clock (k := k) hg).contDiffAt) ?_ hl ?_
      · intro z
        change 0 < jet [some 0,some 0] (k.q.J ∘ k.F) (event s z)
        linarith only [bend z,(abs_le.mp (drift z [some 0,some 0] (by simp))).1]
      · have value (z : Cell b) :
            |k.q.J (k.F (event s z)) - k.q.J (k.F (event b.start z))| ≤ ε^5 :=
          drift z [] (by simp)
        intro p z hp hz
        change k.q.J (k.F (event s p)) < k.q.J (k.F (event s z))
        linarith only [sep p z hp hz,(abs_le.mp (value p)).2,(abs_le.mp (value z)).1]
    · exact signs s hs
  obtain ⟨left,right⟩ := sides
  exact Or.inl (sqrt_spacing_pulled_axes (s := s) (q := k.q) (F := k.F) (ε := ε)
    hr hV lo up per shift smooth (fun _ => (spatial_clock (k := k) hg).contDiffAt)
    two left right y)

/-- Backward-compatible segment route, still paying only the missing
points from the exterior hypothesis. -/
theorem ExteriorJets.spatialTest (old : k.ExteriorJets b ε ρ V) :
    k.SpatialTest b ε ρ V := by
  intro s hs _ smooth two _ y
  right
  intro i hi a ha
  let x := spacingSegment (event s y) i (k.q.J (k.F (event s y))) ρ a
  by_cases hx : ∃ z : Cell b, x = event s z
  · obtain ⟨z,hz⟩ := hx
    change Smooth k.q (k.F x) ∧ ‖jet [i,i] (k.normalizedTrace ε) x‖ ≤ V
    rw [hz]
    exact ⟨smooth z,two z i hi⟩
  · exact old s hs y i hi a ha hx

end Spatial

theorem pressure_jets_of_shrinking_mass_spatial (A D : PressureEnergy.Space)
    (E H c₀ Δ P V B₀ : ℝ) (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hd : 0 < Δ) (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (b : Box), Icc b.lo b.hi ⊆ Icc A D →
      Δ*ε^2 ≤ b.hi 0 - b.lo 0 →
      P ≤ (b.hi 1 - b.lo 1) * (b.hi 2 - b.lo 2) →
    ∀ (k : Cut) (w : RowBounds) (c ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      ε ≤ 1 → c₀*ε ≤ c → 16 ≤ k.N → B₀+1 ≤ w.low →
      k.t dt = 1 → (∀ z : Cell b, k.t (event b.start z) = 0) →
      ContDiff ℝ ∞ k.g → m b.start ≤ H*ε^50 → Time.Clock m b.start b.stop c →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) →
      b.On (fun x => k.q.J (k.F x) ≤ 1) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity k.q k.F ε k.N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
          (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.SpatialTest b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  filter_upwards [self_mem_nhdsWithin,
    MaterialShrink.packed_window (X := State) A D (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun i => Cartesian.spatial_single i)
      E H c₀ Δ P B₀ hH hc₀ hd hp hB₀] with ε he hwin
  change 0 < ε at he
  intro b hsub hwidth harea k w c ρ m he₁ hc hN hw ht hzero hg hm₀ hclock hs hj hmass hr hv hi spatial
  have hside : ∀ i, b.lo i < b.hi i :=
    Fin.cases (sub_pos.mp ((mul_pos hd (pow_pos he 2)).trans_le hwidth)) b.period
  have hJ (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) :
      k.q.J (k.F (event s z)) ∈ Icc (m s) 1 := by
    have hb : BddBelow (range (cutLevel b (k.q.J ∘ k.F) s)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨v,rfl⟩
      exact (hs s h v v.property).self_of_nhds.valid.positive.le
    exact ⟨csInf_le hb ⟨z,rfl⟩,hj s h z z.property⟩
  have near (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) :
      ∀ᶠ y in 𝓝 (event s z), ContDiffAt ℝ ∞ (state k.q ∘ k.F) y :=
    material_packed_near hg (hs s h z z.property)
  have both := hwin b.lo b.hi hsub hside hwidth harea b.start b.stop c m k.N
    (state k.q ∘ k.F) (k.q.J ∘ k.F) (pulledPositionJet k.q k.F)
    he₁ hc hN hm₀ hclock hJ near hmass hi
  have driftN (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) (β : Word) (hβ : β.length ≤ 2) :
      ‖jet β (k.normalizedTrace ε) (event s z) -
        jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ ε^4 :=
    ((both s h z β).1 (by omega)).2
  have two (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) (β : Word) (hβ : β.length ≤ 2) :
      ‖jet β (k.normalizedTrace ε) (event s z)‖ ≤ V+1 := by
    have hh := (driftN s h z β hβ).trans (pow_le_one₀ he.le he₁)
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hh)).trans
      (add_le_add (hv z β hβ) le_rfl)
  have spacing (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) (β : Word) (hβ : β.length ≤ 2) :
      |jet β (k.q.J ∘ k.F) (event s z) - jet β (k.q.J ∘ k.F) (event b.start z)| ≤ ε^5 := by
    let L : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
    have project (u) (hu : u ∈ Icc b.start b.stop) :
        jet β (k.q.J ∘ k.F) (event u z) = L (jet β (state k.q ∘ k.F) (event u z)) :=
      jet_linear (near u hu z).self_of_nhds L β
    rw [project s h,project _ (left_mem_Icc.mpr b.time),← map_sub,← Real.norm_eq_abs]
    let a := jet β (state k.q ∘ k.F) (event s z) - jet β (state k.q ∘ k.F) (event b.start z)
    exact (norm_fst_le a.2.1).trans ((norm_fst_le a.2).trans ((norm_snd_le a).trans
      (((both s h z β).1 (by omega)).1)))
  constructor
  · intro s h z hz β hβ
    rw [entry_event (s := s) ht (hzero ⟨z,hz⟩)]
    exact ((both s h ⟨z,hz⟩ β).1 (by omega)).1
  intro s h z hz
  let u : Cell b := ⟨z,hz⟩
  change k.PressureJets w (event s z) (m (event s z none)) ε (V+1) ρ
  rw [event_none]
  refine ⟨hs s h z hz,hr u (Metric.mem_closedBall.mpr ?_),hclock.pos s h,
    (hJ s h u).1,(hJ s h u).2,fun i => two s h u [i] (by simp),?_,?_⟩
  · rw [dist_eq_norm]
    exact driftN s h u [] (by simp)
  · exact spatial s h hg (fun v => (hs s h v v.property).self_of_nhds)
      (fun v i _ => two s h v [i,i] (by simp)) (spacing s h) u
  · intro β _ hβ
    have hlow := (both s h u β).2 hβ
    rw [shrink_low_eq] at hlow
    exact hlow.trans hw

/-- Legacy specialization for callers with exterior segment data. -/
theorem pressure_jets_of_shrinking_mass (A D : PressureEnergy.Space)
    (E H c₀ Δ P V B₀ : ℝ) (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hd : 0 < Δ) (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (b : Box), Icc b.lo b.hi ⊆ Icc A D →
      Δ*ε^2 ≤ b.hi 0 - b.lo 0 →
      P ≤ (b.hi 1 - b.lo 1) * (b.hi 2 - b.lo 2) →
    ∀ (k : Cut) (w : RowBounds) (c ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      ε ≤ 1 → c₀*ε ≤ c → 16 ≤ k.N → B₀+1 ≤ w.low →
      k.t dt = 1 → (∀ z : Cell b, k.t (event b.start z) = 0) →
      ContDiff ℝ ∞ k.g → m b.start ≤ H*ε^50 → Time.Clock m b.start b.stop c →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) →
      b.On (fun x => k.q.J (k.F x) ≤ 1) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity k.q k.F ε k.N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
          (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.ExteriorJets b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  filter_upwards [pressure_jets_of_shrinking_mass_spatial A D E H c₀ Δ P V B₀ hH hc₀ hd hp hB₀] with ε run
  intro b sub width area k w c ρ m small rate order budget time zero clock cap falls
    smooth upper mass region two initial exterior
  exact run b sub width area k w c ρ small rate order budget time zero clock cap falls
    smooth upper mass region two initial exterior.spatialTest

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.pressure_jets_of_shrinking_mass_spatial
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.pressure_jets_of_shrinking_mass
