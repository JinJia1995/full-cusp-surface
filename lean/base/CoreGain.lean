import CoreData
import FirstSlope

/-!
# The spacing bound rules out a first loss of invertibility

An upper bound for the spacing at a given label controls the slope at
its inverse image only. We first show that every central physical point
is such an image. We then use the same bound on each positive prefix.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ v s T Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {U : D → E}

variable {C : Corridor}
  {h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s}
  {g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}

theorem OnCorridor.root (align : OnCorridor C U h) (ok : Realizes h g)
    (τ : ℝ) (ht : τ ∈ Icc t₀ s) (z : Icc lo up) :
    let x := ax.point τ z
    InnerRoot (branchLabel e a l b U₀ U x) (C.m τ) (C.M τ) (l x) (g.φ x) ∧
    graphJ g.q ax.point τ z = (branchSlope e a l b U x (g.φ x))⁻¹ := by
  have result := ok.inverse τ ht z
  dsimp only at result
  rw [align.1,align.2.1,align.2.2,Function.comp_apply,Function.comp_apply,
    (ax.at_point τ z).1] at result
  exact result

set_option maxHeartbeats 1500000 in
theorem BoundaryControl.identify (edge : BoundaryControl ax b U₀ C U t₀ v)
    (smooth : ContDiff ℝ ∞ U) (pos : Increasing ax b C U t₀ s) (hs : s ∈ Icc t₀ v)
    (align : OnCorridor C U h) (ok : Realizes h g)
    (z : Icc lo up) (p : ℝ) (hp : p ∈ Icc (C.left s) (C.right s)) :
    ∃ w, graphMap e a l g.φ (ax.point s w) = ax.point s z + (p-l (ax.point s z)) • e a ∧
      graphJ g.q ax.point s w = (branchSlope e a l b U (ax.point s z) p)⁻¹ := by
  let P := branchLabel e a l b U₀ U (ax.point s z)
  have endpt : s ∈ Icc t₀ s := ⟨hs.1,le_rfl⟩
  have mono : StrictMonoOn P (Icc (C.m s) (C.M s)) :=
    branch_strict (fun q _ => branch_deriv smooth _ q) (pos s endpt z)
  obtain ⟨hm,hmid,hM⟩ := edge.order s hs
  have inside : p ∈ Icc (C.m s) (C.M s) := ⟨hm.trans hp.1,hp.2.trans hM⟩
  obtain ⟨_,hl,hr,_⟩ := edge.labels s hs z
  have reach : P p ∈ Icc (-R) R :=
    ⟨hl.le.trans (mono.monotoneOn ⟨hm,hmid.trans hM⟩ inside hp.1),
      (mono.monotoneOn inside ⟨hm.trans hmid,hM⟩ hp.2).trans hr.le⟩
  obtain ⟨w,hw,shift⟩ := ax.relabel s z _ reach
  obtain ⟨root,j⟩ := align.root ok s endpt w
  have eq : g.φ (ax.point s w) = p := by
    apply Eq.symm
    apply root.2.2 p inside
    rw [hw,shift,branchLabel_shift ax.frame.2.1]
  refine ⟨w,?_,?_⟩
  · unfold graphMap
    rw [eq,shift,fiber_shift ax.frame.2.1]
  · rw [j,eq,shift,branchSlope_shift ax.frame.2.1]

variable [Fintype κ] [CompleteSpace D] [FiniteDimensional ℝ E]

/-- Every estimate in this hypothesis is tested after constructing a
graph on a closed interval where strict positivity still holds. -/
def PrefixBound (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (r : D → Q ι E) (A : E → E →L[ℝ] E)
    (U₀ : E) (C : Corridor) (U : D → E) (t₀ v Tmax c : ℝ) : Prop :=
  ∀ s ∈ Icc t₀ v, ∀ h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s,
    OnCorridor C U h →
    ∀ g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax,
      Realizes h g → ∀ z, graphJ g.q ax.point s z ≤ 1+c

set_option maxHeartbeats 2000000 in
theorem CoreLaw.gain (law : CoreLaw ax b S r A U₀ C U t₀ v)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (edge : BoundaryControl ax b U₀ C U t₀ v) (hr : ContDiff ℝ ∞ r) (hv : v ≤ Tmax)
    {c : ℝ} (cap : PrefixBound ax b S r A U₀ C U t₀ v Tmax c)
    (hs : s ∈ Icc t₀ v) (pos : Increasing ax b C U t₀ s)
    (z : Icc lo up) (p : ℝ) (hp : p ∈ Icc (C.left s) (C.right s)) :
    (1+c)⁻¹ ≤ branchSlope e a l b U (ax.point s z) p := by
  obtain ⟨h,align⟩ := law.invert span edge hs pos
  have valid : s ∈ Icc t₀ Tmax := ⟨hs.1,hs.2.trans hv⟩
  obtain ⟨g,ok⟩ := h.realize ax.continuous hr valid
  obtain ⟨w,_,j⟩ := edge.identify law.smooth pos hs align ok z p hp
  have bound := cap s hs h align g ok w
  rw [j] at bound
  obtain ⟨hm,_,hM⟩ := edge.order s hs
  have dp := pos s ⟨hs.1,le_rfl⟩ z p ⟨hm.trans hp.1,hp.2.trans hM⟩
  have hlow := inv_anti₀ (inv_pos.mpr dp) bound
  rwa [inv_inv] at hlow

set_option maxHeartbeats 2000000 in
theorem CoreLaw.persist (law : CoreLaw ax b S r A U₀ C U t₀ v)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (edge : BoundaryControl ax b U₀ C U t₀ v) (hr : ContDiff ℝ ∞ r) (hv : v ≤ Tmax)
    {c : ℝ} (hc : 0 < c) (cap : PrefixBound ax b S r A U₀ C U t₀ v Tmax c) :
    Increasing ax b C U t₀ v := by
  have hD : Continuous (fun w : ℝ × Icc lo up × ℝ =>
      branchSlope e a l b U (ax.point w.1 w.2.1) w.2.2) :=
    (branch_continuous law.smooth).comp
      ((ax.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  exact slope_persistence (D := fun τ z p => branchSlope e a l b U (ax.point τ z) p)
    hD C.cm C.cM C.cl C.cr (inv_pos.mpr (add_pos one_pos hc)) edge.order edge.initial edge.ends
    (fun _ hs => law.gain span edge hr hv cap hs)

end
end Cusp.StripNorm
