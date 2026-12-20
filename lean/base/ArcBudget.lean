import RegularArc
import ArcRoots

/-!
# From the initial mass to a single set of comparison charts

Take the label margin small enough both to select the scalar root and
to pay for the change of position in the spatial jet estimate. The
two thresholds are independent of the slice, the particular arc, the
compact set of labels and the two physical solutions.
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

variable [FiniteDimensional ℝ D]

set_option maxHeartbeats 5500000 in
theorem MovingRegion.arc_budget
    (test : UniformTest b S K M H) (laws : SymbolLaws b S A K) (region : NormalRows.Region b K W)
    (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) (ax : Axes e t a y θ l lo up ref.r)
    {R : Region e t (Axes.origin e t) ax.L E k N L} (P : MovingRegion R ax.k)
    (dom : JetDomain b A K) (he : 0 < η) (margin : JetMargin dom ref L η) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R ax.k U V →
    mass e t N R.lo R.up (Axes.origin e t) ax.L U V R.start ≤ δ^2 →
    R.Compatible a y b A → ∀ s ∈ Icc R.start R.stop, |s-Plane.T w x₀| < 2*ref.r →
    ∀ α β : ℝ, α < β → (∀ p ∈ Icc α β, |p| < 2*ref.r) →
    (∀ p ∈ Icc α β, 0 < deriv (ref.track s) p) →
    |ref.track s α| ≤ L → |ref.track s β| ≤ L →
    BoxContains ax P s (ref.track s α) (ref.track s β) → ref.TrackTrace θ l V s α β →
    ∀ Z : Set (Icc lo up), IsCompact Z →
    (∀ z ∈ Z, l (ax.point s z) ∈ Icc (α+ref.r/4) (β-ref.r/4)) →
    PatchCover (dom.family test ax (f x₀) L R.sys.order) P U V ax.point s Z
      (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) (planePosition l θ ref.ξ (w ∘ ref.ξ)) := by
  letI := FiniteDimensional.complete ℝ E
  let σ := min (ref.r/4) (η/2/L)
  have hr := ref.width
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have small : L*σ ≤ η/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  obtain ⟨d₁,h₁,roots⟩ := P.arc_roots b hσ
  obtain ⟨d₂,h₂,jets⟩ := P.arc_jet ax he small
  have hd := lt_min h₁ h₂
  refine ⟨min d₁ d₂,hd,?_⟩
  intro U V sol mass law s hs time α β lt inside pos left right box trace Z compact band
  let X := ax.point s
  let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  let m := ref.track s α
  let m' := ref.track s β
  have room (z) (hz : z ∈ Z) : l (X z) ∈ Ioo α β := by
    obtain ⟨ha,hb⟩ := band z hz
    exact ⟨(lt_add_of_pos_right _ (by positivity : 0 < ref.r/4)).trans_le ha,
      hb.trans_lt (sub_lt_self _ (by positivity : 0 < ref.r/4))⟩
  have wall (z : Icc lo up) := ref.wall_arc wave lt inside time pos e a l (X z) V
    sol.regular.hv (trace.line ax z)
  have plane (z) (hz : z ∈ Z) :=
    trace.position wave ax pos z (Ioo_subset_Icc_self (room z hz))
  have cont : Continuous X := ax.continuous.comp (continuous_const.prodMk continuous_id)
  have init₁ := mass.trans (pow_le_pow_left₀ hd.le (min_le_left _ _) 2)
  have init₂ := mass.trans (pow_le_pow_left₀ hd.le (min_le_right _ _) 2)
  have order := (wall (Classical.choice ax.nonempty)).1
  have endpts : ∀ x ∈ X '' Z, branchLabel e a l b (f x₀) V x m + σ ≤ l x ∧
      l x ≤ branchLabel e a l b (f x₀) V x m' - σ := by
    rintro _ ⟨z,hz,rfl⟩
    have eq := (wall z).2.2
    unfold m m'
    rw [eq.1,eq.2]
    exact ⟨(add_le_add le_rfl (min_le_left _ _)).trans (band z hz).1,
      (band z hz).2.trans (sub_le_sub_left (min_le_left _ _) _)⟩
  obtain ⟨Φ,hΦ,ok⟩ := roots U V sol init₁ s hs a ax.spatial.1 l (f x₀)
    (X '' Z) m m' ψ (compact.image cont) order
    (by rintro _ ⟨z,_,rfl⟩; exact box.cover z)
    (by rintro _ ⟨z,_,rfl⟩; exact (wall z).2.1) endpts
    (by rintro _ ⟨z,hz,rfl⟩; exact plane z hz)
  have atLabel (z) (hz : z ∈ Z) := ok (X z) ⟨z,hz,rfl⟩
  have sub (z) (hz : z ∈ Z) : Φ (X z) ∈ Icc m m' :=
    Ioo_subset_Icc_self ((atLabel z hz).1.self_of_nhds).1
  have bounds (p) (hp : p ∈ Icc m m') : |p| ≤ L :=
    abs_le.mpr ⟨(abs_le.mp left).1.trans hp.1,hp.2.trans (abs_le.mp right).2⟩
  refine box.regular_arc dom test laws region wave he margin law sol hs time trace compact
    room bounds (fun z => (wall z).2.1) Φ hΦ ?_ sub (fun z hz => (plane z hz).1) ?_
  · intro z hz
    exact (atLabel z hz).1.mono fun _ h => h.2.1
  · intro z hz
    exact jets U V sol init₂ s hs m m' box z _ (sub z hz) _ (plane z hz).1 (atLabel z hz).2

end
end Cusp.Reg
