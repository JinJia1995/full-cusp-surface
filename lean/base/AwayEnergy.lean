import UniformSlice
import PlaneRun
import PointwiseCusp

/-!
# Uniform spatial energy before first contact

The comparison solution controls the complement of a cylinder of radius
5d/2. At the two labels ±r/4, the plane positions are at least 3d from
the center. Thus an error at most d/2 in the graph position still
leaves the entire cylinder in the image of the graph. A positive lower
bound for the spacing then permits a uniform estimate of the spatial
energy in physical coordinates.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal SimpleWave Strip StripNorm Entry Weights MeasureTheory FromGraph
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {S : Q ι E → LocalEnergy.Form E}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K}
  {ax : Axes e t a y θ l lo up ref.r}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {τ d ν j : ℝ}

local notation "T₀" => Plane.T w x₀
local notation "p₀" => ref.track T₀ 0
local notation "t₀" => T₀-τ
local notation "Tmax" => T₀+τ
local notation "R₀" => planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
local notation "ψ₀" => planePosition l θ ref.ξ (w ∘ ref.ξ)

set_option maxHeartbeats 5600000 in
theorem Geometry.away_energy (geo : Geometry ax aux b A ν)
    (wave : Datum b A f w x₀) (hk : IsCompact K)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (base : D → E) (sb : ContDiff ℝ ∞ base) (hd : 0 < d)
    (sep : ∀ q ∈ Icc t₀ Tmax,
      (ref.corridor.left q ≤ p₀-3*d ∧ p₀+3*d ≤ ref.corridor.right q) ∧ ν*(q-t₀) ≤ d)
    (D₀ : ℝ) (hj : 0 < j) :
    ∃ B : ℝ, ∀ {T ε : ℝ} {Ω outer : Set E} {U V field : D → E},
      Evolution ax aux b A Ω t₀ T Tmax U field → 0 < ε →
      Tube ax aux 0 t₀ U → Tube ax aux (t₀-ε) (Tmax+ε) V →
      (∀ x, θ x = t₀ → V x = modify (restartCut l p₀ d) (f x₀) U x) →
      (∀ q ∈ Icc t₀ Tmax, ∀ z, V (ax.cylinder q z) ∈ outer) →
      (∀ q ∈ Icc t₀ Tmax, Integrable (fun z =>
        spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder q z)) m) →
      (∀ q ∈ Icc t₀ Tmax,
        (∫ z, spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder q z) ∂m) ≤ D₀) →
      ∀ {h : ∀ v : Ico t₀ (min T Tmax),
          SliceData e t a y b S ax.point R₀ θ l A (f x₀) ax.period t₀ v}
        {g : Ico t₀ (min T Tmax) →
          GraphInterval e t a y b S ax.point R₀ l A (f x₀) ax.period t₀ Tmax}
        {J : ℝ → Icc lo up → ℝ},
      (∀ v : Ico t₀ (min T Tmax), RootRange ax b (f x₀) ref.corridor field t₀ v K) →
      (∀ v, OnCorridor ref.corridor (prefixField θ (e t) t₀ (min T Tmax) field v) (h v)) →
      (∀ v, Realizes (h v) (g v)) → FieldLabels ax field ref.corridor g J →
      (∀ v, graphJ (g v).q ax.point v = J v) →
      (∀ v, (g v).low (n+1) ψ₀ v ≤ d/2) →
      (∀ s ∈ Ico t₀ T, ref.c*(T-s) ≤ leastSpacing J s) →
      ∀ v ∈ Ico t₀ T, j ≤ ref.c*(T-v) →
        (∀ z, field (ax.cylinder v z) ∈ Prod.fst '' K ∪ outer) ∧
        Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) field base (ax.cylinder v z)) m ∧
        (∫ z, spatialDensity e t (2*sob (n+1)+1) field base (ax.cylinder v z) ∂m) ≤ B := by
  have hr := planeState_smooth ι l θ (wave.smooth.comp ref.smooth) ref.smooth
    (wave.speed.comp ref.smooth)
  have hψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  obtain ⟨B,est⟩ := uniform_slice (b := b) (S := S) (A := A) (U₀ := f x₀)
    ax m t₀ Tmax p₀ (5*d/6) (d/2) base sb hr hψ hk hj D₀
  refine ⟨B,?_⟩
  intro T ε Ω outer U V field ev he old new trace rangeV finite bound
  unfold FieldLabels
  rw [min_eq_left ev.last]
  intro h g J range align ok labels spacing low gap v hv hjv
  let i : Ico t₀ T := ⟨v,hv⟩
  let G := g i
  let F := prefixField θ (e t) t₀ T field i
  have active : v ∈ Icc t₀ Tmax := ⟨hv.1,hv.2.le.trans ev.last⟩
  have vt : v ∈ Icc t₀ (i:ℝ) := ⟨hv.1,le_rfl⟩
  have time : v ∈ Icc t₀ G.stop := ⟨hv.1,(ok i).stop.ge⟩
  have phys : G.U = F := (ok i).physical.trans (align i).1
  have sf : ContDiff ℝ ∞ F := (ev.prefix i).1.smooth
  have smooth : ContDiff ℝ ∞ G.U := by rw [phys]; exact sf
  have germ (x : D) (ht : θ x = v) : G.U =ᶠ[𝓝 x] field := by
    rw [phys]
    exact prefixField_germ θ (e t) t₀ T field i ev.start (by rw [ht]; exact vt)
  have kgap (z) : j ≤ graphJ G.q ax.point v z := by
    have boundJ : BddBelow (Set.range (J v)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨q,rfl⟩
      rw [← show graphJ G.q ax.point v = J v from spacing i]
      exact (G.eqn v time q).positive.le
    rw [show graphJ G.q ax.point v = J v from spacing i]
    exact (hjv.trans (gap v hv)).trans (csInf_le boundJ (mem_range_self z))
  -- Recover the entries from the physical first jet at the actual root.
  have inside (z : Icc lo up) : G.q (ax.point v z) ∈ K := by
    let q := G.φ (ax.point v z)
    let x := ax.labelLine v z q
    have same := germ x (ax.labelLine_coord v z q).1
    have jet : physicalJet e G.U x = physicalJet e field x :=
      Prod.ext same.eq_of_nhds (funext fun k => (Germ.mixed_eventuallyEq e [k] same).eq_of_nhds)
    have src := G.eqn v time z
    have recov : G.q (ax.point v z) = recover a y b (physicalJet e G.U x) :=
      (src.chart.entry_recover src.position smooth).eq_of_nhds
    obtain ⟨root,inv⟩ := labels i v vt z
    have pos : 0 < J v z := (hj.trans_le (kgap z)).trans_eq (congrFun (spacing i) z)
    have slope : 0 < branchSlope e a l b field (ax.point v z) q :=
      inv_pos.mp (pos.trans_eq inv)
    rw [recov,jet]
    exact interior_subset (range i v vt z q root slope)
  let center := centerSet lo up p₀ (5*d/6)
  have cover (z : ℝ × Icc lo up) (hz : z ∈ center) :
      ∃ q, graphMap e a l G.φ (ax.point v q) = ax.cylinder v z := by
    let Φ := fun p => G.φ (ax.labelLine v z.2 p)
    have cont : Continuous Φ :=
      (G.initial z.2).position.continuous.comp
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
    have dev (p) (hp : p ∈ Icc (-ref.r) ref.r) : |Φ p - ref.track v p| ≤ d/2 := by
      have val := (GraphInterval.position_low ax G hψ (s := v) (low i) (ax.withLabel z.2 p)).1
      rw [ax.point_withLabel v z.2 hp] at val
      simpa only [Φ,planePosition,(ax.labelLine_coord v z.2 p).1,
        (ax.labelLine_coord v z.2 p).2,Reference.track] using val
    have h₁ := dev (-(ref.r/4)) (by constructor <;> linarith only [ref.width])
    have h₂ := dev (ref.r/4) (by constructor <;> linarith only [ref.width])
    obtain ⟨left,right⟩ := (sep v active).1
    change ref.track v (-(ref.r/4)) ≤ p₀-3*d at left
    change p₀+3*d ≤ ref.track v (ref.r/4) at right
    obtain ⟨lo',hi'⟩ := abs_le.mp (show |z.1-p₀| ≤ 3*(5*d/6) from hz)
    have target : z.1 ∈ Icc (Φ (-(ref.r/4))) (Φ (ref.r/4)) := by
      constructor <;> linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,lo',hi',left,right]
    obtain ⟨p,hp,eq⟩ := intermediate_value_Icc
      (by linarith only [ref.width] : -(ref.r/4) ≤ ref.r/4) cont.continuousOn target
    have room : p ∈ Icc (-ref.r) ref.r := by
      constructor <;> linarith only [ref.width,hp.1,hp.2]
    refine ⟨ax.withLabel z.2 p,?_⟩
    rw [ax.point_withLabel v z.2 room,graphMap,show G.φ (ax.labelLine v z.2 p)=z.1 from eq]
    exact fiber_shift ax.frame.2.1 (ax.point v z.2) (p-l (ax.point v z.2)) z.1
  have compare := geo.arc_propagation hd he ev.start (ev.positive.trans_le ev.last)
    ev.positive ev.last old new (f x₀) trace ev.smooth ev.per ev.early ev.seam
    (fun x hx => (ev.phys x hx).2)
  have outside (z) (hz : z ∉ center) : G.U =ᶠ[𝓝 (ax.cylinder v z)] V := by
    obtain ⟨h₁,h₂⟩ := ax.cylinder_coord v z
    rw [phys]
    refine ((compare i).2 (ax.cylinder v z) (by rw [h₁]; exact vt) ?_).germ sf new.smooth
    rw [h₁,h₂,abs_of_nonneg (sub_nonneg.mpr hv.1)]
    have out : 3*(5*d/6) < |z.1-p₀| := lt_of_not_ge hz
    linarith only [out,hd,(sep v active).2]
  have atCylinder (z) := germ (ax.cylinder v z) (ax.cylinder_coord v z).1
  have density : (fun z => spatialDensity e t (2*sob (n+1)+1) field base (ax.cylinder v z)) =
      (fun z => spatialDensity e t (2*sob (n+1)+1) G.U base (ax.cylinder v z)) := by
    funext z
    unfold spatialDensity
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [(Germ.mixed_eventuallyEq e α (atCylinder z)).eq_of_nhds]
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [← (atCylinder z).eq_of_nhds]
    by_cases hz : z ∈ center
    · obtain ⟨q,hq⟩ := cover z hz
      rw [← hq]
      exact Or.inl ⟨_,inside q,(G.eqn v time q).chart.physical.pull.eq_of_nhds⟩
    · rw [(outside z hz).eq_of_nhds]
      exact Or.inr (rangeV v active z)
  · rw [density]
    have cont : Continuous (ax.cylinder v) :=
      ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
    exact integrable_of_exterior e t _ m _ cont _ _ _ smooth new.smooth sb
      (center_compact _ _ _ _) outside (finite v active)
  · rw [density]
    exact est v active G time smooth inside (low i) kgap cover V new.smooth outside
      (finite v active) (bound v active)

end
end Cusp.Reg
