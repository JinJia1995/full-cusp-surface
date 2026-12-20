import SpectralRange
import CoreGain

/-!
# Two continuation arguments

At a proposed first loss of positive slope, the interior slope has a
uniform lower bound at all earlier times. To get this bound up to time
s we work on the closed interval ending at s. On that interval positivity
is already known. We first continue the coefficient range on the interval,
and only then use the graph estimate to improve the slope.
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

variable [Fintype κ] [CompleteSpace D] [FiniteDimensional ℝ E]

set_option maxHeartbeats 3500000 in
theorem UniformTest.spectral_closure (test : UniformTest b S K M H)
    (compact : IsCompact K) (hr : ContDiff ℝ ∞ r)
    (smooth : ContDiff ℝ ∞ U) (per : ∀ i, Function.Periodic U (ax.period i))
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (edge : BoundaryControl ax b U₀ C U t₀ v) (hv : v ≤ Tmax)
    (margin : ∀ τ ∈ Icc t₀ Tmax, ∀ z p, ‖p-r (ax.point τ z)‖ ≤ ε → p ∈ interior K)
    (initial : EntryRange ax b U₀ C U t₀ K)
    (localLaw : ∀ τ ∈ Icc t₀ v, RootRange ax b U₀ C U t₀ τ K →
      CoreLaw ax b S r A U₀ C U t₀ τ)
    (est : IntervalControl ax b S r A U₀ C U t₀ v Tmax ε c)
    (hc : 0 < c) (hstart : t₀ ≤ v) :
    Increasing ax b C U t₀ v ∧ RootRange ax b U₀ C U t₀ v K ∧
    CoreLaw ax b S r A U₀ C U t₀ v := by
  have rangeOn {s} (hs : s ∈ Icc t₀ v) (pos : Increasing ax b C U t₀ s) :=
    test.range_on_prefix compact hr smooth per span edge hv margin initial localLaw est hs pos
  have hD : Continuous (fun w : ℝ × Icc lo up × ℝ =>
      branchSlope e a l b U (ax.point w.1 w.2.1) w.2.2) :=
    (branch_continuous smooth).comp
      ((ax.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  have remain : Increasing ax b C U t₀ v := by
    refine slope_persistence (D := fun τ z p => branchSlope e a l b U (ax.point τ z) p)
      hD C.cm C.cM C.cl C.cr (inv_pos.mpr (add_pos one_pos hc)) edge.order edge.initial edge.ends ?_
    intro s hs pos
    have law := localLaw s hs (rangeOn hs pos)
    have cap : PrefixBound ax b S r A U₀ C U t₀ s Tmax c := by
      intro τ ht h align g ok z
      have ht' : τ ∈ Icc t₀ v := ⟨ht.1,ht.2.trans hs.2⟩
      have sub : Increasing ax b C U t₀ τ := fun u hu => pos u ⟨hu.1,hu.2.trans ht.2⟩
      exact (est τ ht' (localLaw τ ht' (rangeOn ht' sub)) h align g ok z).2
    exact law.gain span (edge.cut hs.2) hr (hs.2.trans hv) cap ⟨hs.1,le_rfl⟩ pos
  have last : v ∈ Icc t₀ v := ⟨hstart,le_rfl⟩
  exact ⟨remain,rangeOn last remain,localLaw v last (rangeOn last remain)⟩

end
end Cusp.StripNorm
