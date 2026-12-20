import JetDomain
import PlaneTrace

/-!
# Recovering a smooth graph on a compact set of labels

Only the state and the transverse slopes enter the eigenpair. The physical
jet domain places these arguments in the projection of the open coefficient
region. At each point we choose a lift to obtain the symbol identities and
smoothness of the polarization nearby. No continuity of the lift is needed.
-/
namespace Cusp.Entry
open Set Filter Frame Chain FromGraph Normal SimpleWave StripNorm Strip
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E}
  {K W : Set (Q ι E)} {S : Q ι E → LocalEnergy.Form E} {M H : ℝ}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {n : ℕ} {lo up : Point n}

set_option maxHeartbeats 1800000 in
theorem JetDomain.charts (dom : JetDomain b A K) (test : UniformTest b S K M H)
    (laws : SymbolLaws b S A K) (region : NormalRows.Region b K W)
    (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (ax : Axes e t a y θ l lo up ref.r) {s : ℝ} {Z : Set (Icc lo up)}
    (compact : IsCompact Z) {U : D → E} {Φ : D → ℝ}
    (hu : ContDiff ℝ ∞ U) (hφ : ContDiff ℝ ∞ Φ)
    (inside : ∀ z ∈ Z, spatialJet e a y U (graphMap e a l Φ (ax.point s z)) ∈ dom.P)
    (root : ∀ z ∈ Z, ∀ᶠ x in 𝓝 (ax.point s z), branchLabel e a l b (f x₀) U x (Φ x) = l x)
    (eqn : ∀ z ∈ Z, ∀ᶠ x in 𝓝 (graphMap e a l Φ (ax.point s z)),
      mixed e [t] U x + A (U x) (mixed e [a] U x) +
        (∑ i, b.D i (U x) (mixed e [y i] U x)) = 0) :
    ∃ q : D → Q ι E, ContDiff ℝ ∞ q ∧ ∀ z ∈ Z,
      ChartData e t a y b q (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ))
        Φ l U A (f x₀) (ax.point s z) := by
  let X := ax.point s '' Z
  let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
  have cont : Continuous (ax.point s) :=
    ax.continuous.comp (continuous_const.prodMk continuous_id)
  have compactX : IsCompact X := compact.image cont
  have roots : ∀ x ∈ X, ∀ᶠ u in 𝓝 x, branchLabel e a l b (f x₀) U u (Φ u) = l u := by
    rintro _ ⟨z,hz,rfl⟩
    exact root z hz
  have positive : ∀ x ∈ X, 0 < branchSlope e a l b U x (Φ x) := by
    rintro _ ⟨z,hz,rfl⟩
    exact dom.den _ (inside z hz)
  have localData : ∀ x ∈ X, LevelLaw e t a y b r Φ l U A (f x₀) x ∧
      ∀ᶠ p in 𝓝 (Symbols.uk (levelGraph e a y l b U Φ x)), ContDiffAt ℝ ∞ b.R p := by
    rintro _ ⟨z,hz,rfl⟩
    let x := ax.point s z
    obtain ⟨q,hq,huk⟩ := dom.inside _ (inside z hz)
    change Symbols.uk q = Symbols.uk (levelGraph e a y l b U Φ x) at huk
    obtain ⟨matrix,normalized,kernel⟩ := laws.near region hq
    have regular : ∀ᶠ p in 𝓝 (Symbols.uk q), ContDiffAt ℝ ∞ b.R p :=
      (vary_arguments hq).mono fun _ hp => (test.regular _ (interior_subset hp)).R
    rw [huk] at matrix normalized kernel regular
    exact ⟨⟨ax.fixed,ax.frame.2.1,ax.frame.2.2.2,eqn z hz,matrix,normalized,kernel,
      regular.self_of_nhds,plane_zero ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ) x,
      plane_spacing (wave.smooth.comp ref.smooth) ref.smooth (wave.speed.comp ref.smooth)
        ax.frame.2.2.2 ax.frame.2.2.1 x⟩,regular⟩
  obtain ⟨q,hq,_,chart⟩ := LevelLaw.extend compactX (fun x hx => (localData x hx).1)
    hφ hu roots positive (fun x hx => (localData x hx).2)
  exact ⟨q,hq,fun z hz => (chart _ (mem_image_of_mem _ hz)).1⟩

end
end Cusp.Entry
