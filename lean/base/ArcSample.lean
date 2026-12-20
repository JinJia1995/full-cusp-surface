import UniversalPair
import ArcCell

/-!
# A comparison sample from one physical interval

Both positions lie in the same interval, so the segment joining them
stays there. Differentiating a spatial word along the segment appends
the longitudinal direction. This accounts for the extra derivative
in the reference bound.
-/
namespace Cusp.Entry
open Set Frame Chain FromGraph Normal SimpleWave Strip
open scoped ContDiff
noncomputable section

variable {ι κ E : Type} {D : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {l θ : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {n : ℕ} {lo up : Point n} {R₀ : ℝ}

def JetDomain.sample (dom : JetDomain b A K) (ax : Axes e t a y θ l lo up R₀)
    {U V : D → E} {φ ψ : D → ℝ} {q r : D → Q ι E} {s : ℝ}
    (z : Icc lo up) {m M L : ℝ} {N : ℕ}
    (actual : ChartData e t a y b q r φ l U A U₀ (ax.point s z))
    (reference : ChartData e t a y b r r ψ l V A U₀ (ax.point s z))
    (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (bounds : ∀ p ∈ Icc m M, |p| ≤ L)
    (hp : φ (ax.point s z) ∈ Icc m M) (hq' : ψ (ax.point s z) ∈ Icc m M)
    (slope : ∀ p ∈ Icc m M, 1 ≤ branchSlope e a l b V (ax.point s z) p)
    (word : ∀ p ∈ Icc m M, ∀ α : List κ, α.length ≤ N+2 → t ∉ α →
      ‖mixed e α V (ax.labelLine s z p)‖ ≤ L)
    (physical : spatialJet e a y U (graphMap e a l φ (ax.point s z)) ∈ dom.P)
    (plane : spatialJet e a y V (graphMap e a l ψ (ax.point s z)) ∈ dom.P) :
    Sample e t a y b l A U₀ N L dom where
  x := ax.point s z
  u := U
  v := V
  φ := φ
  ψ := ψ
  q := q
  r := r
  actual := actual
  reference := reference
  hu := hu
  hv := hv
  hφ := hφ
  hψ := hψ
  hq := hq
  hr := hr
  left := bounds _ hp
  right := bounds _ hq'
  slope := by
    intro d hd
    obtain ⟨p,hin,loc⟩ := segment_mem (e := e) (a := a) (l := l) hp hq' hd
    rw [loc]
    exact slope p hin
  along := by
    intro α hα ht d hd
    obtain ⟨p,hin,loc⟩ := segment_mem (e := e) (a := a) (l := l) hp hq' hd
    rw [loc,← Embedding.mixed_append]
    exact word p hin _ (by rw [List.length_append,List.length_singleton]; omega)
      (by simp [ht,Ne.symm ax.spatial.1])
  stored α hα ht := word _ hq' α (by omega) ht
  physical := physical
  plane := plane

end
end Cusp.Entry
