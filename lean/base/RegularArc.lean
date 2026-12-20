import TrackTrace
import FiberTrace
import ArcJet
import ArcSample
import JetCharts

/-!
# Building the comparison charts on a compact set of labels

The inverse position has already been found by the scalar equation.
The derivative bound for the reference solution and the initial mass
bound the two spatial jets at their respective positions. The compact
coefficient set then supplies all data needed to reconstruct the charts.
-/
namespace Cusp.Reg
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
open Entry

variable [DecidableEq ι] [FiniteDimensional ℝ E]
  {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
  {R : Region e t (Axes.origin e t) ax.L E k N L} {P : MovingRegion R ax.k}
  {s α β η : ℝ} {Z : Set (Icc lo up)} {U V : D → E}

/-- The same neighborhood is used at the entrance and on both sides. -/
def JetMargin (dom : JetDomain b A K) (ref : Reference b f w x₀ K) (L η : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ ref.r → ∀ d : E, ‖d‖ ≤ L → 1 ≤ b.ℓ d →
    ∀ p : E × E × (ι → E), ‖p - (f (ref.ξ u),d,0)‖ ≤ η → p ∈ dom.P

set_option maxHeartbeats 4000000 in
omit [DecidableEq κ] in
theorem BoxContains.regular_arc
    (box : BoxContains ax P s (ref.track s α) (ref.track s β))
    (dom : JetDomain b A K) (test : UniformTest b S K M H)
    (laws : SymbolLaws b S A K) (region : NormalRows.Region b K W)
    (wave : Datum b A f w x₀) (he : 0 < η) (margin : JetMargin dom ref L η)
    (law : R.Compatible a y b A) (sol : Live R ax.k U V) (hs : s ∈ Icc R.start R.stop)
    (time : |s-Plane.T w x₀| < 2*ref.r) (trace : ref.TrackTrace θ l V s α β)
    (compact : IsCompact Z)
    (band : ∀ z ∈ Z, l (ax.point s z) ∈ Ioo α β)
    (bounds : ∀ p ∈ Icc (ref.track s α) (ref.track s β), |p| ≤ L)
    (slope : ∀ z, ∀ p ∈ Icc (ref.track s α) (ref.track s β),
      1 ≤ branchSlope e a l b V (ax.point s z) p)
    (Φ : D → ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (root : ∀ z ∈ Z, ∀ᶠ x in 𝓝 (ax.point s z), branchLabel e a l b (f x₀) U x (Φ x) = l x)
    (sub : ∀ z ∈ Z, Φ (ax.point s z) ∈ Icc (ref.track s α) (ref.track s β))
    (plane : ∀ z ∈ Z, planePosition l θ ref.ξ (w ∘ ref.ξ) (ax.point s z) ∈
      Icc (ref.track s α) (ref.track s β))
    (close : ∀ z ∈ Z, let x := ax.point s z
      ‖spatialJet e a y U (graphMap e a l Φ x) -
        spatialJet e a y V (graphMap e a l (planePosition l θ ref.ξ (w ∘ ref.ξ)) x)‖ ≤ η) :
    PatchCover (dom.family test ax (f x₀) L R.sys.order) P U V ax.point s Z
      (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) (planePosition l θ ref.ξ (w ∘ ref.ξ)) := by
  let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  let X := ax.point s
  have hu := sol.regular.hu
  have hv := sol.regular.hv
  have jets (z) (hz : z ∈ Z) :
      spatialJet e a y U (graphMap e a l Φ (X z)) ∈ dom.P ∧
      spatialJet e a y V (graphMap e a l ψ (X z)) ∈ dom.P := by
    let Y := graphMap e a l ψ (X z)
    let d := mixed e [a] V Y
    have trace' := trace.germ ax z (band z hz)
    have hd : ‖d‖ ≤ L :=
      box.word sol hs z _ (plane z hz) [a] (by simp) (by simp [Ne.symm ax.spatial.1])
    have ha : |l (X z)| ≤ ref.r := by
      rw [(ax.at_point s z).2]
      exact abs_le.mpr (ax.label_mem z)
    have jet : spatialJet e a y V Y = (f (ref.ξ (l (X z))),d,0) :=
      Prod.ext trace'.self_of_nhds (Prod.ext rfl
        (funext (ref.trace_jet wave ax V s z hv trace').2))
    have applyMargin := margin _ ha d hd (slope z _ (plane z hz))
    refine ⟨applyMargin _ ?_,applyMargin _ ?_⟩
    · rw [← jet]
      exact close z hz
    · rw [← jet]
      exact (show ‖spatialJet e a y V Y - spatialJet e a y V Y‖ ≤ η by
        rw [sub_self,norm_zero]; exact he.le)
  obtain ⟨q,hq,actual⟩ := dom.charts test laws region ref wave ax compact hu hΦ
    (fun z hz => (jets z hz).1) root (fun z hz => (box.equations law sol hs z _ (sub z hz)).1)
  have hψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  have hr := planeState_smooth ι l θ (wave.smooth.comp ref.smooth) ref.smooth (wave.speed.comp ref.smooth)
  refine ⟨hs,Φ,q,?_,box.slice Φ sub⟩
  intro z hz
  have reference := ref.trace_chart wave laws region ax V s z hv time (trace.germ ax z (band z hz))
    (box.equations law sol hs z _ (plane z hz)).2
  let sample := dom.sample (N := N) ax z (actual z hz) reference hu hv hΦ hψ hq hr
    bounds (sub z hz) (plane z hz) (slope z) (box.word sol hs z) (jets z hz).1 (jets z hz).2
  exact ⟨sample,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end Cusp.Reg
