import ClosedSlice

/-!
# Slice estimates under the temporary bounds

On a closed prefix the temporary norm bound gives a family of slices.
The temporary maximum bounds every low derivative of the graph difference.
Both facts are available while proving the energy balance on that prefix.
-/
namespace Cusp.StripNorm.Slab
open Set MeasureTheory Slice Weights Chain Frame
open scoped ContDiff
noncomputable section

variable {ι E κ D Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {m : Measure Ω} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {d N : ℕ}
  {e : κ → D} {t : κ} {X : ℝ → Ω → D} {u q r : D → Q ι E} {f : D → ℝ}
  {B : Finset (List κ)} {C a b radius C₀ D₀ : ℝ} {K : Set (Q ι E)}

section Family
variable (w : Slab m μ J d N e t X u f B C a b)
include w

/-- One family on the prefix keeps all constants uniform in the slice. -/
def prefixFamily {v : ℝ} (hv : v ∈ Icc a b)
    (tmp : ∀ s ∈ Icc a v, stripSize m μ J d N e t X u f s ≤ 1 ∧
      envelope d e (join u f) X s ≤ radius) : Family (Icc a v) Ω where
  μ i := μ i
  J i := J i
  F i := stripSize m μ J d N e t X u f i
  pos i := w.pos i ⟨i.property.1,i.property.2.trans hv.2⟩
  small i := (w.one i ⟨i.property.1,i.property.2.trans hv.2⟩ (tmp i i.property).1).small ()
  cont _ := w.spacing.comp (continuous_const.prodMk continuous_id)
  lo i := w.lower i ⟨i.property.1,i.property.2.trans hv.2⟩
  hi i := w.upper i ⟨i.property.1,i.property.2.trans hv.2⟩
  nonneg _ := stripSize_nonneg _ _ _ _ _ _ _ _ _ _ _
  boot i := (tmp i i.property).1

omit [CompactSpace Ω] in
theorem prefix_energy {v : ℝ} (hv : v ∈ Icc a b)
    (tmp : ∀ s ∈ Icc a v, stripSize m μ J d N e t X u f s ≤ 1 ∧
      envelope d e (join u f) X s ≤ radius) :
    Energy m (w.prefixFamily hv tmp) d N e t (fun s => X s) (fun _ => u) (fun _ => f) :=
  ⟨fun _ => w.chart.comp (continuous_const.prodMk continuous_id),
    fun _ => w.field, fun _ => w.position, fun s =>
      (w.energy s ⟨s.property.1,s.property.2.trans hv.2⟩ (tmp s s.property).1).identity ()⟩

theorem prefix_low {v : ℝ}
    (tmp : ∀ s ∈ Icc a v, stripSize m μ J d N e t X u f s ≤ 1 ∧
      envelope d e (join u f) X s ≤ radius)
    (α : List κ) (hα : α.length < 7 * sob d) (s : ℝ) (hs : s ∈ Icc a v) (z : Ω) :
    ‖mixed e α u (X s z)‖ ≤ radius := by
  have hh := w.low_iff.mp (tmp s hs).2 α hα z
  rw [join_mixed e α w.field w.position] at hh
  exact (norm_fst_le _).trans hh

end Family

/-- The order condition and the spatial embedding of the graph difference
are explicit. All hypotheses about the values of the fields on slices
are restricted to the current prefix. -/
theorem prefix_setup (w : Slab m μ J d N e t X (q-r) f B C a b)
    {v : ℝ} (hv : v ∈ Icc a b)
    (tmp : ∀ s ∈ Icc a v, stripSize m μ J d N e t X (q-r) f s ≤ 1 ∧
      envelope d e (join (q-r) f) X s ≤ radius)
    (hd : 2 ≤ d) (htop : 2 * s₀ d ≤ (N : ℝ)) (hK : Convex ℝ K)
    (hr : ContDiff ℝ ∞ r)
    (here : ∀ s ∈ Icc a v, ∀ z, q (X s z) ∈ K) (there : ∀ s ∈ Icc a v, ∀ z, r (X s z) ∈ K)
    (bg : ∀ α : List κ, α.length ≤ N → ∀ s ∈ Icc a v, ∀ z, ‖mixed e α r (X s z)‖ ≤ C₀)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc a v, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β (mixed e α (q-r)) (X s y)))
    (hJ : ∀ s ∈ Icc a v, ∀ z, (q (X s z)).2.1.1 = J s z) :
    Setup m (w.prefixFamily hv tmp) d N e t (fun s => X s)
      (fun _ => q) (fun _ => r) (fun _ => f) K B radius C₀ D₀ := by
  have hq : ContDiff ℝ ∞ ((q-r)+r) := w.field.add hr
  rw [sub_add_cancel] at hq
  exact ⟨hd,htop,hK,fun _ => hq,fun _ => hr,fun s => here s s.property,
    fun s => there s s.property,fun α hα s => bg α hα s s.property,
    w.prefix_energy hv tmp,fun α hα s => w.prefix_low tmp α hα s s.property,
    ⟨hD,w.spatial,w.order,fun α hα s => emb s s.property α hα⟩,fun s => hJ s s.property⟩

end
end Cusp.StripNorm.Slab
