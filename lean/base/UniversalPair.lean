import JetCompact
import JetSegment
import PlaneCell

/-!
# A regular family fixed before the perturbation

Index the estimates by all chart pairs satisfying the same bounds at
one point. The index type depends on the coefficient set, the order
and the size of the reference, but makes no choice of perturbed data.
The equation supplies the time component of each physical jet.
-/
namespace Cusp.Entry
open Set Filter Frame Chain FromGraph Normal SimpleWave StripNorm Strip
open scoped Topology ContDiff
noncomputable section

variable {ι κ E : Type} {D : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {l θ : D →L[ℝ] ℝ} {S : Q ι E → LocalEnergy.Form E} {A : E → E →L[ℝ] E}
  {K W : Set (Q ι E)} {M H L : ℝ} {U₀ : E} {n k N : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

structure Sample (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (l : D →L[ℝ] ℝ) (A : E → E →L[ℝ] E) (U₀ : E) (N : ℕ)
    (L : ℝ) (dom : JetDomain b A K) where
  x : D
  u : D → E
  v : D → E
  φ : D → ℝ
  ψ : D → ℝ
  q : D → Q ι E
  r : D → Q ι E
  actual : ChartData e t a y b q r φ l u A U₀ x
  reference : ChartData e t a y b r r ψ l v A U₀ x
  hu : ContDiff ℝ ∞ u
  hv : ContDiff ℝ ∞ v
  hφ : ContDiff ℝ ∞ φ
  hψ : ContDiff ℝ ∞ ψ
  hq : ContDiff ℝ ∞ q
  hr : ContDiff ℝ ∞ r
  left : |φ x| ≤ L
  right : |ψ x| ≤ L
  slope : ∀ s ∈ Icc (0:ℝ) 1, 1 ≤ b.ℓ (mixed e [a] v (fiberPoint e a l φ ψ x s))
  along : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ s ∈ Icc (0:ℝ) 1,
    ‖mixed e [a] (mixed e α v) (fiberPoint e a l φ ψ x s)‖ ≤ L
  stored : ∀ α : List κ, α.length ≤ N+1 → t ∉ α →
    ‖mixed e α v (graphMap e a l ψ x)‖ ≤ L
  physical : spatialJet e a y u (graphMap e a l φ x) ∈ dom.P
  plane : spatialJet e a y v (graphMap e a l ψ x) ∈ dom.P

variable [DecidableEq ι] [FiniteDimensional ℝ E] {R : ℝ}

def JetDomain.family (dom : JetDomain b A K) (test : UniformTest b S K M H)
    (ax : Axes e t a y θ l lo up R) (U₀ : E) (L : ℝ) (ord : N ≤ 2*k+1) :
    RegularPair e t a y b l A U₀
      (fun i : Sample e t a y b l A U₀ N L dom => i.x) k N
      Sample.u Sample.v Sample.φ Sample.ψ Sample.q Sample.r where
  order := ord
  label := ax.spatial.1
  transverse := ax.spatial.2
  actual i := i.actual
  reference i := i.reference
  hu i := i.hu
  hv i := i.hv
  hφ i := i.hφ
  hψ i := i.hψ
  hq i := i.hq
  hr i := i.hr
  L := L
  left i := i.left
  right i := i.right
  c := 1
  positive := one_pos
  slope i := i.slope
  along α hα ht i := i.along α hα ht
  stored α hα ht i := i.stored α hα ht
  P := dom.P
  compact := dom.compact
  physical i := i.physical
  plane i := i.plane
  hA := dom.hA
  hD := dom.hD
  B := (dom.full test ax.dirs).choose
  closed := (dom.full test ax.dirs).choose_spec.1
  here i := (dom.full test ax.dirs).choose_spec.2.2.2 _
    i.physical i.actual.physical.entry_time.eq_of_nhds
  there i := (dom.full test ax.dirs).choose_spec.2.2.2 _
    i.plane i.reference.physical.entry_time.eq_of_nhds
  den := (dom.full test ax.dirs).choose_spec.2.1
  hR := (dom.full test ax.dirs).choose_spec.2.2.1

end
end Cusp.Entry
