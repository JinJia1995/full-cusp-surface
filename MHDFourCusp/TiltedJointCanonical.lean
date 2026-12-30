import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedJointPositive
import MHDFourCusp.TiltedJointCellGeometry
import MHDFourCusp.HighRateTube

/-!
# The positive pressure estimate on the standard shrinking box

The incoming chart is given on the original, fixed aperture. Its minimum
is unchanged on restriction. The translated cut, its two cutoffs, the
parent compact set, and the rate for the material estimate are chosen
here. The spatial test may use the signs on the two walls instead
of any pressure values or derivatives beyond this box.

The compact set used to choose the constants covers one unit of tilted
time. This is not a restriction on the prefix: if it reached time one,
the estimate up to one would give a clock forcing it to be shorter.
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
open CartesianEnergy (bottom)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression
  (ReadyFace narrow_incoming restrictFace rate_identity)
open scoped ContDiff

namespace EntryData
variable {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ} {δ ε K G D r : ℝ}

theorem initial_minimum (h : k.EntryData b B i ψ δ ε K G) :
    cutMinimum b (k.q.J ∘ k.F) b.start = μ B k.q B.start := by
  have eq : range (cutLevel b (k.q.J ∘ k.F) b.start) = range (level B k.q B.start) := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨⟨z,h.cell ▸ z.property⟩,?_⟩
      change k.q.J (event B.start z) = k.q.J (k.F (event b.start z))
      rw [h.entry_point]
    · rintro ⟨z,rfl⟩
      let y : Cell b := ⟨z,h.cell.symm ▸ z.property⟩
      refine ⟨y,?_⟩
      change k.q.J (k.F (event b.start y)) = k.q.J (event B.start y)
      rw [h.entry_point]
  rw [cutMinimum,eq]
  rfl

/-- The entrance label is independent of tilted time. The rate comes
from the original derivative error, not from a tube on the prefix. -/
theorem incoming_of_face (h : k.EntryData b B i ψ δ ε K G)
    (hsmall : (K+1)*ε^2 ≤ i.k/2*ε) (hr : ε^2 ≤ r/2) (htilt : ε^2 ≤ 1/2)
    (hdata : ∀ z ∈ Icc B.lo B.hi,
      let p := event B.start z
      SmallCoefficient.Low k.q p ε D ∧ dist (k.q.U p) MHD.rest ≤ r/2 ∧
        ‖(state k.q p).2.1.2‖ ≤ 1/2) :
    b.On (fun x => k.Incoming x ε D (i.k/2) r) := by
  intro s _ z hz
  let y : Cell b := ⟨z,hz⟩
  have sm := (h.chart _ (left_mem_Icc.mpr b.time) y y.property).self_of_nhds
  rw [h.entry_point y] at sm
  have eq : k.F (k.entry (event s y)) = event B.start y := by
    rw [entry_event (s := s) h.time (h.zero y),h.entry_point y]
  obtain ⟨hl,hu,hg⟩ := hdata y (h.cell ▸ y.property)
  change k.Incoming (event s y) ε D (i.k/2) r
  constructor <;> rw [eq]
  · exact sm
  · exact hl
  · exact (add_le_add hu hr).trans_eq (add_halves r)
  · exact (add_le_add hg htilt).trans_eq (add_halves (1:ℝ))
  · rw [rate_identity sm]
    have hv := (abs_le.mp (h.face.derivative y (h.cell ▸ y.property))).2
    linarith only [hv,hsmall]

end EntryData

/-- The original aperture d is fixed before the order. The intermediate
jet budget may depend on the order; the collar and initial energy
bounds may also depend on the chosen aperture Δ. The conclusion covers
every nonnegative endpoint for which the stated regularity holds. -/
theorem canonical_positive_family (i : Family) (e : Eigen) {K W : Set Q}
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
      b.On (k.AtPoint ε M L) →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E →
      m 0 = μ B q B.start ∧ s ≤ 2*ε^50 ∧ Time.Clock m 0 s (clockFactor i*ε) ∧
      b.On (fun x => k.FirstDrift x ε) ∧
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) ∧
      ∀ v ∈ Icc 0 s, k.energy b m v < 4*E ∧
        k.energy b m v + (∫ u in (0:ℝ)..v, b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m 0 + Q₀*ε^45) := by
  obtain ⟨r,hr,hspeed⟩ := material_speed_radius
  obtain ⟨G,_,hG⟩ := entry_profile_bound_family Ξ d
  obtain ⟨n,hn,cal⟩ := positive_from_entry_family i e t Ξ reg hΩ (entryParent_compact d)
    ht hb hy hD hV hρ
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN B₀ hB
  refine ⟨w,we,wK,wu,?_⟩
  intro δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,win⟩ := prices (i.k/2) δ G₀ L₁ H₁ Λ K₀ G
    (half_pos i.k_pos) hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY
  have hP : 0 < (2*Real.pi)^2 := by positivity
  obtain ⟨Q₀,hwin⟩ := win (bottom d) (CartesianEnergy.top d) M L E _ Y hE hP hY
  refine ⟨Q₀,?_⟩
  have hjet := entry_jets_of_trial_spatial i (bottom d) (CartesianEnergy.top d) N M L (4*E) Y Δ _ V B₀ K₀ G (Δ/2)
    (by omega) (half_pos hΔ) hΔ hP (hV.trans hB)
  obtain ⟨a,ha,ha₁,margin⟩ := four_clock_margin (fun j => (1+G)*K₀ + G*j.k)
  have small : ∀ᶠ ε : ℝ in 𝓝 0,
      ε^2 < min (r/2) (1/2) ∧ (K₀+1)*ε < i.k/2 := by
    exact ((show ContinuousAt (fun x : ℝ => x^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt_min (half_pos hr) (by norm_num : (0:ℝ) < 1/2))).and
      ((show ContinuousAt (fun x : ℝ => (K₀+1)*x) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using half_pos i.k_pos))
  filter_upwards [hwin,hjet,narrow_incoming i hΔ hd,EntryData.shrinking_geometry Δ hd,
    Ioo_mem_nhdsGT ha,small.filter_mono nhdsWithin_le_nhds] with ε hbound jets narrow geo he sm
  obtain ⟨hw,restrict⟩ := narrow
  obtain ⟨cut,hcut⟩ := LowerMatrix.profile hw
  refine ⟨hw,cut,hcut,?_⟩
  intro ψ mem htime hnormal hper B q s hs r₁ r₂ k b m heq ready trace hΦ hu hdata hchart point collar spatial
    region two initial start
  obtain ⟨sub,same,face,tr⟩ := restrict B q r₁ r₂ K₀ ready trace
  have width : Δ*ε^2 ≤ d := by
    have ht' := (sub (right_mem_Icc.mpr (restrictFace B hw).sides)).2 0
    rw [face.right,ready.right,CartesianEnergy.top_zero,CartesianEnergy.top_zero] at ht'
    exact ht'
  have hψ := mem.smooth
  have fixed := fun x => invariant_derivative ψ x dt (hψ.differentiable (by simp) x) (htime x)
  have entry : k.EntryData b (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ G :=
    EntryData.of_ready hw hs face ht hb hy rfl rfl hψ fixed (hG ψ mem _ width) hchart
  have regular := (entry.periodic hy hper hΦ hu).regular_of_profile hcut point (entry.germs hnormal)
  have hin : b.On (fun x => k.Incoming x ε D (i.k/2) r) :=
    entry.incoming_of_face (by nlinarith only [mul_le_mul_of_nonneg_right sm.2.le he.1.le])
      (lt_min_iff.mp sm.1).1.le (lt_min_iff.mp sm.1).2.le (fun z hz => hdata z (sub hz))
  obtain ⟨label,inc,width₀,area⟩ := geo entry
  have radius : (Δ/2)*ε^2 ≤ Δ*ε^2 :=
    mul_le_mul_of_nonneg_right (half_le_self hΔ.le) (sq_nonneg _)
  have he₁ := he.2.le.trans ha₁
  have hshort : 2*ε^50 < 1 := by
    have hpow : ε^50 ≤ ε^2 := pow_le_pow_of_le_one he.1.le he₁ (by decide)
    linarith only [hpow,(lt_min_iff.mp sm.1).2]
  have ball (z : Cell b) :
      Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region := by
    change Metric.closedBall (LowerMatrix.normalized ε (state k.q (k.F (event b.start z))))
      (ε^4) ⊆ w.region
    rw [entry.entry_point,wK]
    exact region z
  have on_unit (u : ℝ) (ht' : u ∈ Icc 0 s) (hu₁ : u ≤ 1) :
      let b' := entryBox hw ht'.1
      u ≤ 2*ε^50 ∧ Time.Clock m 0 u (clockFactor i*ε) ∧
      b'.On (fun x => k.FirstDrift x ε) ∧
      b'.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) ∧
      ∀ v ∈ Icc 0 u, k.energy b m v < 4*E ∧
        k.energy b m v + (∫ a in (0:ℝ)..v, b.mass (k.dissipation m (clockFactor i*ε)) a) ≤
          2*(k.energy b m 0 + Q₀*ε^45) := by
    intro b'
    have subtime := Icc_subset_Icc_right (a := (0:ℝ)) ht'.2
    have ep : k.EntryData b' (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ G :=
      entry.through_time ht'
    have reg' : k.Regular b' := regular.through_time ht'
    have point' : b'.On (k.AtPoint ε M L) := fun v hv => point v (subtime hv)
    have col : k.CollarJets b' Y := fun v hv => collar v (subtime hv)
    have space : k.SpatialTest b' ε ρ (V+1) := fun v hv => spatial v (subtime hv)
    have bound := hbound ψ mem htime hnormal k b' (restrictFace B hw) (Δ*ε^2) r r₁ r₂ (Δ*ε^2)
      rfl rfl (by rw [we]; exact heq) rfl hcut (fun v hv => label v (subtime hv))
      ep tr (ep.periodic hy hper hΦ hu) (entryBox_on_parent hw ht'.1 width hu₁)
      hspeed (fun v hv => hin v (subtime hv)) inc width₀ area radius rfl reg' point' col space
      ball two initial start
    obtain ⟨drift,hjets⟩ := jets b' (restrictFace B hw) k w ψ (Δ*ε^2) r₁ r₂ (Δ*ε^2) ρ
      rfl wu.ge ep tr radius rfl inc width₀ area reg' point' (ep.germs hnormal)
      (fun v hv => (bound v hv).1.le) col ball two initial space
    have clock := (ep.entry_clock he.1 he₁ (margin ε he.1 he.2.le i) drift).1
    refine ⟨?_,clock,drift,hjets,bound⟩
    have htime' := ep.short_window he.1 clock u (right_mem_Icc.mpr ht'.1) b.lo
      (left_mem_Icc.mpr b.sides)
    let y : Cell b' := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
    have decomp : event u y = event 0 y + u • dt := by
      change u • dt + Cartesian.spatial 2 y = (0:ℝ) • dt + Cartesian.spatial 2 y + u • dt
      rw [zero_smul,zero_add,add_comm]
    change |k.t (event u y)| ≤ 2*ε^50 at htime'
    rw [decomp,map_add,show k.t (event 0 y) = 0 from ep.zero y,map_smul,ep.time,
      smul_eq_mul,mul_one,zero_add,abs_of_nonneg ht'.1] at htime'
    exact htime'
  have hs₁ : s ≤ 1 := by
    by_contra! hlong
    exact (not_lt.mpr (on_unit 1 ⟨zero_le_one,hlong.le⟩ le_rfl).1) hshort
  exact ⟨entry.initial_minimum.trans same,on_unit s (right_mem_Icc.mpr hs) hs₁⟩

/-- Specialization to the singleton family. -/
theorem canonical_positive (i : Family) (e : Eigen) {K W : Set Q}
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
      b.On (k.AtPoint ε M L) →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E →
      m 0 = μ B q B.start ∧ s ≤ 2*ε^50 ∧ Time.Clock m 0 s (clockFactor i*ε) ∧
      b.On (fun x => k.FirstDrift x ε) ∧
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) ∧
      ∀ v ∈ Icc 0 s, k.energy b m v < 4*E ∧
        k.energy b m v + (∫ u in (0:ℝ)..v, b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m 0 + Q₀*ε^45) := by
  obtain ⟨r,hr,n,hn,cal⟩ := canonical_positive_family i e t (.fixed ψ hψ) reg hΩ ht hb hy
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

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_positive
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_positive_family
