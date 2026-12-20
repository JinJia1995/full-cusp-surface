import CuspRun
import CenterWindow

/-!
# The two side intervals and the exterior of the central cylinder

The same finite propagation estimate applies to every side point
and to the whole complement of the central cylinder. In particular
the exterior needed at a restart has no separate covering hypothesis.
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
variable {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K}
  {ax : Axes e t a y θ l lo up ref.r}
  {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {outer : Set E} {τ d ε : ℝ}

local notation "T₀" => Plane.T w x₀
local notation "p₀" => ref.track T₀ 0

variable [IsLocallyFiniteMeasure m]

set_option maxHeartbeats 4400000 in
theorem Geometry.plane_run (geo : Geometry ax aux b A ν)
    (lc : LocalTheory ax aux b A Ω m base) (ev : Evolution ax aux b A Ω (T₀-τ) T (T₀+τ) U field)
    (sb : ContDiff ℝ ∞ base) (compact : IsCompact outer)
    (safe : Prod.fst '' K ∪ outer ⊆ Ω) (hd : 0 < d) (he : 0 < ε)
    (sep : ∀ q ∈ Icc (T₀-τ) (T₀+τ),
      (ref.corridor.left q ≤ p₀-3*d ∧ p₀+3*d ≤ ref.corridor.right q) ∧ ν*(q-(T₀-τ)) ≤ d)
    (old : Tube ax aux 0 (T₀-τ) U) (new : Tube ax aux (T₀-τ-ε) (T₀+τ+ε) V)
    (trace : ∀ x, θ x = T₀-τ → V x = modify (restartCut l p₀ d) (f x₀) U x)
    (range : ∀ q ∈ Icc (T₀-τ) (T₀+τ), ∀ z, V (ax.cylinder q z) ∈ outer)
    (finite : ∀ q ∈ Icc (T₀-τ) (T₀+τ), Integrable (fun z =>
      spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder q z)) m)
    (cont : ContinuousOn (fun q => ∫ z, spatialDensity e t (2*sob (n+1)+1)
      V base (ax.cylinder q z) ∂m) (Icc (T₀-τ) (T₀+τ))) :
    let t₀ := T₀-τ
    let Tmax := T₀+τ
    let F := prefixField θ (e t) t₀ (min T Tmax) field
    (∀ v, ArcAgreement ref ax U V (F v) τ v) ∧
    ∃ run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax F (n+1) K m n U V,
    (∀ v z, θ (run.Y v z) = (v : ℝ)) ∧
    (∀ s ∈ Ioo t₀ (min T Tmax), ∀ z p, ∃ u, run.slices s u = ax.labelLine s z p) ∧
    (∀ v, ∀ z ∈ run.center v, ∃ z' p, p ∈ Icc (ref.corridor.left v) (ref.corridor.right v) ∧
      ax.point v z' + (p-l (ax.point v z')) • e a = run.Y v z) := by
  intro t₀ Tmax F
  dsimp only [F]
  rw [min_eq_left ev.last]
  have compare := geo.arc_propagation hd he ev.start (ev.positive.trans_le ev.last)
    ev.positive ev.last old new (f x₀) trace ev.smooth ev.per ev.early ev.seam
    (fun x hx => (ev.phys x hx).2)
  have active (v : Ico t₀ T) : (v : ℝ) ∈ Icc t₀ Tmax :=
    ⟨v.property.1,v.property.2.le.trans ev.last⟩
  have far (s q : ℝ) (hs : s ∈ Icc t₀ Tmax) (hq : 3*d ≤ |q-p₀|) :
      d + ν*|s-t₀| < |q-p₀| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hd,hq,(show ν*(s-t₀) ≤ d from (sep s hs).2)]
  constructor
  · intro v
    have side (s) (hs : s ∈ Icc t₀ (v : ℝ)) (z) (q : ℝ)
        (hq : q ≤ ref.corridor.left s ∨ ref.corridor.right s ≤ q) :
        Related κ n (prefixField θ (e t) t₀ T field v) V (ax.labelLine s z q) := by
      have time : s ∈ Icc t₀ Tmax := ⟨hs.1,hs.2.trans (active v).2⟩
      obtain ⟨left,right⟩ := (sep s time).1
      obtain ⟨h₁,h₂⟩ := ax.labelLine_coord s z q
      apply (compare v).2
      · rwa [h₁]
      rw [h₁,h₂]
      apply far s q time
      rcases hq with h|h
      · linarith only [h,left,neg_le_abs (q-p₀)]
      · linarith only [h,right,le_abs_self (q-p₀)]
    exact ⟨fun z q _ => (compare v).1 _ (ax.labelLine_coord _ z q).1,
      fun s hs z q hq => side s hs z q (Or.inl hq.2),
      fun s hs z q hq => side s hs z q (Or.inr hq.1)⟩
  have outside (v : Ico t₀ T) (z) (hz : z ∉ centerSet lo up p₀ d) :
      Related κ n (prefixField θ (e t) t₀ T field v) V (ax.cylinder v z) := by
    obtain ⟨h₁,h₂⟩ := ax.cylinder_coord v z
    apply (compare v).2
    · rw [h₁]
      exact ⟨v.property.1,le_rfl⟩
    rw [h₁,h₂]
    exact far v z.1 (active v) (le_of_not_ge hz)
  obtain ⟨run,sl,read,cent⟩ := geo.run lc ev sb compact safe new.smooth range finite cont outside
  refine ⟨run,fun v z => by rw [read]; exact (ax.cylinder_coord _ z).1,?_,?_⟩
  · intro s _ z p
    rw [sl]
    exact ⟨(p,z),rfl⟩
  · intro v z hz
    rw [cent] at hz
    rw [read]
    refine ⟨z.2,z.1,?_,rfl⟩
    obtain ⟨left,right⟩ := (sep v (active v)).1
    obtain ⟨low,high⟩ := abs_le.mp (show |z.1-p₀| ≤ 3*d from hz)
    constructor <;> linarith only [left,right,low,high]

end
end Cusp.Reg
