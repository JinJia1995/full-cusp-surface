import OpenSolution
import CenterMass
import FiniteSpeed

/-!
# From physical local existence to the restart used in the energy proof

Outside a fixed central cylinder the actual field agrees locally with
the auxiliary solution. Compactness controls the interior. A short
solution based at any later slice overlaps a longer prefix. The two
times in this overlap and the requisite comparison domains are chosen
in the proof.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s r h v c ν : ℝ} {U V : D → E} {x : D}

variable [Fintype κ] [DecidableEq κ]
  {Ω : Set E} {m : Measure (ℝ × Icc lo up)}
  {base field : D → E} {T : ℝ}

variable [IsLocallyFiniteMeasure m] {K : Set (Q ι E)} {outer : Set E}

set_option maxHeartbeats 3500000 in
theorem Geometry.run (geo : Geometry ax aux b A ν)
    (lc : LocalTheory ax aux b A Ω m base) (ev : Evolution ax aux b A Ω s T r U field)
    (sb : ContDiff ℝ ∞ base) (compact : IsCompact outer)
    (safe : Prod.fst '' K ∪ outer ⊆ Ω) {p d : ℝ} (sv : ContDiff ℝ ∞ V)
    (range : ∀ q ∈ Icc s r, ∀ z, V (ax.cylinder q z) ∈ outer)
    (finite : ∀ q ∈ Icc s r, Integrable (fun z =>
      spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder q z)) m)
    (cont : ContinuousOn (fun q => ∫ z, spatialDensity e t (2*sob (n+1)+1)
      V base (ax.cylinder q z) ∂m) (Icc s r))
    (outside : ∀ v : Ico s T, ∀ z ∉ centerSet lo up p d,
      Related κ n (prefixField θ (e t) s T field v) V (ax.cylinder v z)) :
    ∃ run : NativeRun e t a y b A ax.period s T r (prefixField θ (e t) s T field)
        (n+1) K m n U V, run.slices = ax.cylinder ∧
      (∀ v, run.Y v = ax.cylinder v) ∧ (∀ v, run.center v = centerSet lo up p d) := by
  obtain ⟨L,hL,volume,profile⟩ := center_mass ax m s r p d base sb
  let Y := ax.cylinder
  let F := prefixField θ (e t) s T field
  let S := centerSet lo up p d
  have hc : IsCompact S := center_compact _ _ _ _
  have times (v : Ico s T) : (v : ℝ) ∈ Icc s r := ⟨v.property.1,v.property.2.le.trans ev.last⟩
  have regular (v : Ico s T) : Integrable (fun z =>
      spatialDensity e t (2*sob (n+1)+1) (F v) base (Y v z)) m := by
    have cy : Continuous (Y v) :=
      ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
    have smooth := (ev.prefix v).1.smooth
    exact integrable_of_exterior e t _ m _ cy _ _ _ smooth sv sb hc
      (fun z hz => (outside v z hz).germ smooth sv) (finite v (times v))
  refine ⟨{
    Y := fun v => Y v
    center := fun _ => S
    base := base
    outer := outer
    domain := Ω
    L := L
    bounded := hL
    compact := compact
    safe := safe
    measurable := fun _ => hc.measurableSet
    finite := fun _ => hc.measure_lt_top
    volume := fun _ => volume
    outside := outside
    profile := fun v => profile v (times v)
    regular := regular
    slices := Y
    range_aux := range
    aux_finite := finite
    aux_cont := cont
    chart := fun _ => rfl
    clock := θ
    continuous := θ.continuous
    read := fun q z => (ax.cylinder_coord q z).1
    periodic := fun i x => by rw [map_add,(ax.common_period i).1,add_zero]
    solution := fun v => (ev.prefix v).1.step geo.law (ev.prefix v).2.1 (ev.prefix v).2.2
    maximal := fun q hq last w sol => ev.maximal q ⟨hq,last,w,sol⟩
    local_time := ?_ },rfl,fun _ => rfl,fun _ => rfl⟩
  intro H hH good M hM
  obtain ⟨τ,ht,solve⟩ := lc.solve H hH good M hM
  refine ⟨τ,ht,?_⟩
  intro v valid bound
  have pre := (ev.prefix v).1
  obtain ⟨W,live,trace,image⟩ := solve v (F v) pre.smooth pre.per valid (regular v) bound
  let endTime := min r ((v : ℝ)+τ)
  have longer : (v : ℝ) < endTime :=
    lt_min (v.property.2.trans_le ev.last) (lt_add_of_pos_right _ ht)
  have sub : Icc (v : ℝ) endTime ⊆ Icc (v : ℝ) ((v : ℝ)+τ) :=
    Icc_subset_Icc_right (min_le_right _ _)
  have step := (live.restrict sub).step geo.law trace (fun q hq => image q (sub hq))
  obtain ⟨q,hq,before⟩ := exists_between (lt_min v.property.2 longer)
  obtain ⟨qt,qe⟩ := lt_min_iff.mp before
  obtain ⟨w,hw,wt⟩ := exists_between qt
  let j : Ico s T := ⟨w,v.property.1.trans (hq.trans hw).le,wt⟩
  refine ⟨W,live.smooth,step,j,q,hq,hw,qe,?_⟩
  intro z
  have past : Icc (v : ℝ) (min w endTime) ⊆ Icc s (j : ℝ) :=
    Icc_subset_Icc v.property.1 (min_le_left _ _)
  have active : Icc (v : ℝ) (min w endTime) ⊆ Icc (v : ℝ) ((v : ℝ)+τ) :=
    (Icc_subset_Icc_right (min_le_right _ _)).trans sub
  have time : θ (Y q z) ∈ Ioo (v : ℝ) (min w endTime) := by
    rw [show θ (Y q z) = q from (ax.cylinder_coord q z).1]
    exact ⟨hq,lt_min hw qe⟩
  exact geo.cover ((ev.prefix j).1.restrict past) (live.restrict active)
    (hq.trans (lt_min hw qe)) time

end
end Cusp.Reg
