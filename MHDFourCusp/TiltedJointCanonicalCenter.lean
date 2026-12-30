import MHDFourCusp.TiltedJointCenter
import MHDFourCusp.TiltedJointCanonical

/-!
# Closing the normalized range on a canonical tilted box

Testing the coefficients is needed only on short prefixes whose
centers still lie in the original entrance balls and whose spacing
has not exceeded one. The bootstrap of the normalized time derivative
uses the actual smooth chart and the drift proved by the pressure
estimate. It neither presumes a velocity bound nor uses the clock
outside a tested prefix.
-/
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (Chart Axis dy db Eigen)
open Divergence (dt)
open LowerMaterial
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace narrow_incoming restrictFace)
open scoped ContDiff

/-- A trial condition only. All the labels in the prefix may be
used to establish the pointwise coefficient tests. -/
def CenterTest (k : Cut) (b : Box) (K : Set Q) (ε M L : ℝ) : Prop :=
  ∀ u (hu : u ∈ Icc b.start b.stop), let c := TerminalTrace.through b u hu.1
    u ≤ 3*ε^50 →
    c.On (fun x => k.normalizedTrace ε x ∈ K) →
    c.On (fun x => k.q.J (k.F x) ≤ 1) →
    (∀ s ∈ Icc b.start u, ∀ z : Cell b,
      dist (k.normalizedTrace ε (event s z)) (k.normalizedTrace ε (event b.start z)) ≤ ε^4) →
    c.On (k.AtPoint ε M L)

theorem CenterTest.of_pointwise {k : Cut} {b : Box} {K : Set Q} {ε M L : ℝ}
    (point : ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, s ≤ 3*ε^50 →
      k.normalizedTrace ε (event s z) ∈ K → k.q.J (k.F (event s z)) ≤ 1 →
      dist (k.normalizedTrace ε (event s z)) (k.normalizedTrace ε (event b.start z)) ≤ ε^4 →
      k.AtPoint ε M L (event s z)) :
    k.CenterTest b K ε M L := by
  intro u hu c short center spacing near s hs z hz
  exact point s (Icc_subset_Icc_right hu.2 hs) ⟨z,hz⟩ (hs.2.trans short)
    (center s hs z hz) (spacing s hs z hz) (near s hs ⟨z,hz⟩)

/-- Only the duration and first-order drift consequences of the
positive estimate are used in this argument. -/
theorem EntryData.atPoint_of_test {k : Cut} {B : Box} {i : Family} {ψ : Point → ℝ}
    {K : Set Q} {δ S ε K₀ G V M L : ℝ} {hw : 0 < δ} {hs : 0 ≤ S}
    (h : k.EntryData (entryBox hw hs) B i ψ δ ε K₀ G)
    (he : ε ∈ Ioc 0 1) (hV : 0 ≤ V) (hsmall : 2*ε^4 ≤ 1)
    (hsize : (V+1)*(3*ε^50) ≤ ε^4)
    (hrate : ((1+G)*K₀ + G*i.k)*ε^2 + 2*ε^4 ≤ ε*i.k)
    (test : k.CenterTest (entryBox hw hs) K ε M L)
    (region : ∀ z : Cell (entryBox hw hs),
      Metric.closedBall (LowerMatrix.normalized ε (state k.q (event B.start z))) (ε^4) ⊆ K)
    (two : ∀ z : Cell (entryBox hw hs), ∀ β : Word, β.length ≤ 2 →
      ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V)
    (step : ∀ u (hu : u ∈ Icc 0 S), (entryBox hw hu.1).On (k.AtPoint ε M L) →
      u ≤ 2*ε^50 ∧ (entryBox hw hu.1).On (fun x => k.FirstDrift x ε)) :
    (entryBox hw hs).On (k.AtPoint ε M L) := by
  let b := entryBox hw hs
  let f := fun (s : ℝ) (z : Cell b) => k.normalizedTrace ε (event s z)
  let v := fun (s : ℝ) (z : Cell b) => jet [none] (k.normalizedTrace ε) (event s z)
  have h₀ := left_mem_Icc.mpr hs
  have packed (s) (ht : s ∈ Icc 0 S) (z : Cell b) :
      ContDiffAt ℝ ∞ (state k.q ∘ k.F) (event s z) :=
    (material_packed_near (profile_smooth h.lapse h.profile) (h.chart s ht z z.property)).self_of_nhds
  have normal (s) (ht : s ∈ Icc 0 S) (z : Cell b) :
      ContDiffAt ℝ ∞ (k.normalizedTrace ε) (event s z) :=
    (MaterialShrink.normalUnits (X := State) ε).contDiff.contDiffAt.comp _ (packed s ht z)
  have path : Continuous (fun p : ℝ × Cell b => event p.1 p.2) :=
    (continuous_fst.smul continuous_const).add
      ((Cartesian.spatial 2).continuous.comp continuous_snd.subtype_val)
  have cont (s) (ht : s ∈ Icc 0 S) (z : Cell b) :
      ContinuousAt (fun p : ℝ × Cell b => v p.1 p.2) (s,z) :=
    (step_smooth (normal s ht z) none).continuousAt.comp
      (f := fun p : ℝ × Cell b => event p.1 p.2) path.continuousAt
  have der (s) (ht : s ∈ Icc 0 S) (z : Cell b) :
      HasDerivAt (fun u => f u z) (v s z) s := by
    have hd : HasDerivAt (fun u => event u z) dt s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const dt).add_const (Cartesian.spatial 2 z)
    exact ((normal s ht z).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hd
  have init (z : Cell b) : (f 0 z).2.1.1 ≤ 1 ∧ ‖v 0 z‖ ≤ V ∧ (v 0 z).2.1.1 + 2*ε^4 ≤ 0 := by
    have hz : z.val ∈ Icc B.lo B.hi := h.cell.subset z.property
    refine ⟨(congrArg k.q.J (h.entry_point z)).le.trans (h.face.upper z hz),
      two z [none] (by decide),?_⟩
    have eq : PressureRows.D dt (k.q.J ∘ k.F) (event 0 z) = (v 0 z).2.1.1 :=
      jet_linear (normal 0 h₀ z) TerminalTrace.spacingMap [none]
    have hv := (abs_le.mp (h.entry_rate he.1 he.2 z)).2
    change PressureRows.D dt (k.q.J ∘ k.F) (event 0 z) + ε*i.k ≤ _ at hv
    rw [eq] at hv
    linarith only [hv,hrate]
  have useTest (u) (hu : u ∈ Icc 0 S) (short : u ≤ 3*ε^50)
      (good : ∀ s ∈ Icc 0 u, ∀ z : Cell b, dist (f s z) (f 0 z) ≤ ε^4 ∧ (f s z).2.1.1 ≤ 1) :
      (entryBox hw hu.1).On (k.AtPoint ε M L) := by
    refine test u hu short ?_ (fun s ht z hz => (good s ht ⟨z,hz⟩).2)
      (fun s ht z => (good s ht z).1)
    intro s ht z hz
    let y : Cell b := ⟨z,hz⟩
    have ball : Metric.closedBall (f 0 y) (ε^4) ⊆ K := by
      change Metric.closedBall
        (LowerMatrix.normalized ε (state k.q (k.F (event (entryBox hw hs).start y)))) (ε^4) ⊆ K
      rw [h.entry_point y]
      exact region y
    exact ball (Metric.mem_closedBall.mpr (good s ht y).1)
  refine (center_by_improvement (F := f) (D := v) hs he.1 hV hsmall hsize cont der init ?_).elim
    (useTest S (right_mem_Icc.mpr hs))
  intro u hu short good
  obtain ⟨duration,drift⟩ := step u hu (useTest u hu short good)
  refine ⟨duration,?_⟩
  intro z
  have hd := drift u (right_mem_Icc.mpr hu.1) z z.property [none] (by decide)
  rw [entry_event (s := u) h.time (h.zero z)] at hd
  exact normalized_jet_drift (k := k) he.1 he.2 (packed u hu z) (packed 0 h₀ z) [none] hd

/-- The same choices and estimates as on a positive prefix, without
a global assumption on the range of the normalized centers. -/
theorem canonical_center_family (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = B₀+1 ∧
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (M L E Y : ℝ), 0 < E → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ ψ, Ξ.Mem ψ →
      (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
      (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
      (∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j)) →
    ∀ (B : Box) (q : Chart) (s : ℝ) (hs : 0 ≤ s) (r₁ r₂ : ℝ),
      let k := canonicalCut q B t ψ cut N ν₀ ε
      let b := entryBox hr hs
      let m := cutMinimum b (q.J ∘ k.F)
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) →
      (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) →
      (∀ z ∈ Icc B.lo B.hi, let p := event B.start z
        SmallCoefficient.Low q p ε D ∧ dist (q.U p) MHD.rest ≤ r/2 ∧ ‖(state q p).2.1.2‖ ≤ 1/2) →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth q (k.F y)) →
      k.CenterTest b K ε M L →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E →
      b.On (k.AtPoint ε M L) ∧ m 0 = μ B q B.start ∧ s ≤ 2*ε^50 ∧ Time.Clock m 0 s (clockFactor i*ε) ∧
      b.On (fun x => k.FirstDrift x ε) ∧
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) ∧
      ∀ v ∈ Icc 0 s, k.energy b m v < 4*E ∧
        k.energy b m v + (∫ u in (0:ℝ)..v, b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m 0 + Q₀*ε^45) := by
  obtain ⟨G,_,hG⟩ := entry_profile_bound_family Ξ d
  obtain ⟨r,hr,n,hn,cal⟩ := canonical_positive_family i e t Ξ reg hΩ ht hb hy
    hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN B₀ hB
  refine ⟨w,we,wK,wu,?_⟩
  intro δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,win⟩ := prices δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY
  obtain ⟨Q₀,pos⟩ := win M L E Y hE hY
  refine ⟨Q₀,?_⟩
  filter_upwards [pos,narrow_incoming i hΔ hd,center_margin i ((1+G)*K₀ + G*i.k) V]
    with ε build narrow margin
  obtain ⟨hw,cut,hcut,positive⟩ := build
  obtain ⟨_,restrict⟩ := narrow
  obtain ⟨he,hsmall,hsize',hrate⟩ := margin
  refine ⟨hw,cut,hcut,?_⟩
  intro ψ mem htime hnormal hper B q s hs r₁ r₂ k b m heq ready trace hΦ hu hdata hchart test collar spatial
    region two initial start
  obtain ⟨sub,_,face,_⟩ := restrict B q r₁ r₂ K₀ ready trace
  have width : Δ*ε^2 ≤ d := by
    have ht' := (sub (right_mem_Icc.mpr (restrictFace B hw).sides)).2 0
    rw [face.right,ready.right,CartesianEnergy.top_zero,CartesianEnergy.top_zero] at ht'
    exact ht'
  have hψ := mem.smooth
  have fixed := fun x => invariant_derivative ψ x dt (hψ.differentiable (by simp) x) (htime x)
  have entry : k.EntryData b (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ G :=
    EntryData.of_ready hw hs face ht hb hy rfl rfl hψ fixed (hG ψ mem _ width) hchart
  have onPrefix (u) (h : u ∈ Icc 0 s) (point : (entryBox hw h.1).On (k.AtPoint ε M L)) := by
    have inc := Icc_subset_Icc_right (a := (0:ℝ)) h.2
    exact positive ψ mem htime hnormal hper B q u h.1 r₁ r₂ heq ready trace hΦ hu hdata (fun v hv => hchart v (inc hv))
      point (fun v hv => collar v (inc hv)) (fun v hv => spatial v (inc hv)) region two initial start
  have point := entry.atPoint_of_test he hV hsmall hsize' hrate test region two (by
    intro u h hp
    have obtained := onPrefix u h hp
    exact ⟨obtained.2.1,obtained.2.2.2.1⟩)
  exact ⟨point,onPrefix s (right_mem_Icc.mpr hs) point⟩

/-- Specialization to the singleton family. -/
theorem canonical_center (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (hper : ∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j))
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = B₀+1 ∧
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (M L E Y : ℝ), 0 < E → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ (B : Box) (q : Chart) (s : ℝ) (hs : 0 ≤ s) (r₁ r₂ : ℝ),
      let k := canonicalCut q B t ψ cut N ν₀ ε
      let b := entryBox hr hs
      let m := cutMinimum b (q.J ∘ k.F)
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) →
      (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) →
      (∀ z ∈ Icc B.lo B.hi, let p := event B.start z
        SmallCoefficient.Low q p ε D ∧ dist (q.U p) MHD.rest ≤ r/2 ∧ ‖(state q p).2.1.2‖ ≤ 1/2) →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth q (k.F y)) →
      k.CenterTest b K ε M L →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E →
      b.On (k.AtPoint ε M L) ∧ m 0 = μ B q B.start ∧ s ≤ 2*ε^50 ∧ Time.Clock m 0 s (clockFactor i*ε) ∧
      b.On (fun x => k.FirstDrift x ε) ∧
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) ∧
      ∀ v ∈ Icc 0 s, k.energy b m v < 4*E ∧
        k.energy b m v + (∫ u in (0:ℝ)..v, b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m 0 + Q₀*ε^45) := by
  obtain ⟨r,hr,n,hn,cal⟩ := canonical_center_family i e t (.fixed ψ hψ) reg hΩ ht hb hy
    hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN B₀ hB
  refine ⟨w,we,wK,wu,?_⟩
  intro δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,win⟩ := prices δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY
  obtain ⟨Q₀,ev⟩ := win M L E Y hE hY
  refine ⟨Q₀,ev.mono ?_⟩
  rintro ε ⟨hw,cut,profile,all⟩
  exact ⟨hw,cut,profile,all ψ (ClockProfiles.fixed_mem ψ hψ) htime hnormal hper⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_center
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_center_family
