import SpectralFirst
import SpectralJet
import SpectralScalar

/-!
# Continuation in the coefficient region on a positive prefix

On a fixed interval with positive physical slope the scalar inverse
is smooth. Its full first jet in graph variables can still depend on
the polarization outside the known coefficient region. The projection
to the state and transverse slopes is continuous independently of the
polarization. This distinction allows a first exit argument.

When testing a shorter interval, we build a fresh graph on that interval.
Uniqueness identifies its values with the ones obtained from the scalar
inverse on the longer interval. No estimate for the longer graph is used.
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
variable {C : Corridor} {K : Set (Q ι E)} {M H ε c : ℝ}

/-- The estimate is required only on graphs already constructed on
closed subintervals. The constants do not depend on the end time. -/
def IntervalControl (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (r : D → Q ι E) (A : E → E →L[ℝ] E)
    (U₀ : E) (C : Corridor) (U : D → E) (t₀ v Tmax ε c : ℝ) : Prop :=
  ∀ τ ∈ Icc t₀ v, CoreLaw ax b S r A U₀ C U t₀ τ →
  ∀ h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ τ,
    OnCorridor C U h → ∀ g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax,
    Realizes h g → ∀ z,
      ‖g.q (ax.point τ z)-r (ax.point τ z)‖ ≤ ε ∧ graphJ g.q ax.point τ z ≤ 1+c

def EntryRange (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (U₀ : E) (C : Corridor) (U : D → E) (t₀ : ℝ) (K : Set (Q ι E)) : Prop :=
  ∀ z p, let x := ax.point t₀ z
    InnerRoot (branchLabel e a l b U₀ U x) (C.m t₀) (C.M t₀) (l x) p →
    levelGraph e a y l b U (fun _ => p) x ∈ interior K

variable [Fintype κ] [CompleteSpace D] [FiniteDimensional ℝ E]

set_option maxHeartbeats 3500000 in
theorem UniformTest.range_on_prefix (test : UniformTest b S K M H)
    (compact : IsCompact K) (hr : ContDiff ℝ ∞ r)
    (smooth : ContDiff ℝ ∞ U) (per : ∀ i, Function.Periodic U (ax.period i))
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (edge : BoundaryControl ax b U₀ C U t₀ v) (hv : v ≤ Tmax)
    (margin : ∀ τ ∈ Icc t₀ Tmax, ∀ z p, ‖p-r (ax.point τ z)‖ ≤ ε → p ∈ interior K)
    (initial : EntryRange ax b U₀ C U t₀ K)
    (localLaw : ∀ τ ∈ Icc t₀ v, RootRange ax b U₀ C U t₀ τ K →
      CoreLaw ax b S r A U₀ C U t₀ τ)
    (est : IntervalControl ax b S r A U₀ C U t₀ v Tmax ε c)
    (hs : s ∈ Icc t₀ v) (pos : Increasing ax b C U t₀ s) :
    RootRange ax b U₀ C U t₀ s K := by
  obtain ⟨Φ,hΦ,roots⟩ := edge.scalar smooth per span hs pos
  let Q₁ := levelGraph e a y l b U Φ
  let q := fun τ z => Q₁ (ax.point τ z)
  let ref := fun τ z => r (ax.point τ z)
  have slope (τ) (ht : τ ∈ Icc t₀ s) (z) :
      0 < branchSlope e a l b U (ax.point τ z) (Φ (ax.point τ z)) :=
    pos τ ht z _ (Ioo_subset_Icc_self (roots τ ht z).1)
  have projection : Continuous (Symbols.uk (ι := ι) (E := E)) :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have transfer (τ) (ht : τ ≤ s) (inside : ∀ u ∈ Icc t₀ τ, ∀ z, q u z ∈ interior K) :
      RootRange ax b U₀ C U t₀ τ K := by
    intro u hu z p x root _
    have eq : p = Φ x :=
      (roots u ⟨hu.1,hu.2.trans ht⟩ z).2.2 p (Ioo_subset_Icc_self root.1) root.2.1
    rw [eq]
    exact inside u hu z
  apply transfer s le_rfl
  refine spectral_persistence (q := q) (r := ref) (ε := ε) compact projection
    (hr.continuous.comp ax.continuous) ?_ ?_ ?_ ?_ ?_
  · intro τ ht z
    exact (level_uk_continuousAt (y := y) hΦ smooth (slope τ ht z)).comp
      (x := (τ,z)) ax.continuous.continuousAt
  · intro τ ht z mem
    exact (test.levelGraph_continuousAt (y := y) hΦ smooth (slope τ ht z) mem).comp
      (x := (τ,z)) ax.continuous.continuousAt
  · intro τ ht
    exact margin τ ⟨ht.1,ht.2.trans (hs.2.trans hv)⟩
  · intro z
    exact initial z _ (roots t₀ ⟨le_rfl,hs.1⟩ z)
  · intro τ ht inside z
    have time : τ ∈ Icc t₀ v := ⟨ht.1,ht.2.trans hs.2⟩
    have law := localLaw τ time (transfer τ ht.2 inside)
    have pos' : Increasing ax b C U t₀ τ :=
      fun u hu => pos u ⟨hu.1,hu.2.trans ht.2⟩
    obtain ⟨h,align⟩ := law.invert span (edge.cut time.2) ⟨ht.1,le_rfl⟩ pos'
    have valid : τ ∈ Icc t₀ Tmax := ⟨ht.1,time.2.trans hv⟩
    obtain ⟨g,ok⟩ := h.realize ax.continuous hr valid
    have he : q τ z = g.q (ax.point τ z) :=
      align.levelGraph_eq ok _ ⟨ht.1,le_rfl⟩ z smooth (Φ := Φ) (roots τ ht z)
    rw [he]
    exact (est τ time law h align g ok z).1

end
end Cusp.StripNorm
