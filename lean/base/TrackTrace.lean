import PlaneTrace
import ArcCell
import WallArc

/-!
# From trajectories in physical space to a local graph

The trace holds on a closed label interval for all times near the
comparison time. At an interior label this gives an identity on an
open neighborhood in the graph coordinates. At the endpoints the
identity at the given time still determines the value and the label.
-/
namespace Cusp.SimpleWave
open Set Filter Frame Normal Strip FromGraph
open scoped Topology
noncomputable section

variable {ι : Type} {κ D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ}

theorem Axes.finite_of_span (ax : Axes e t a y θ l lo up R)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) : FiniteDimensional ℝ D := by
  let time : ℝ →ₗ[ℝ] D := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (e t)
  apply Module.Finite.of_surjective (time.coprod ax.L.toLinearMap)
  intro x
  obtain ⟨w,hw⟩ := span x
  exact ⟨(θ x,w),hw.symm⟩

namespace Reference
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}
  {V : D → E} {s α β : ℝ}

def TrackTrace (ref : Reference b f w x₀ K) (θ l : D →L[ℝ] ℝ)
    (V : D → E) (s α β : ℝ) : Prop :=
  ∀ᶠ τ in 𝓝 s, ∀ u ∈ Icc α β, ∀ x, θ x = τ → l x = ref.track τ u → V x = f (ref.ξ u)

namespace TrackTrace
variable (h : ref.TrackTrace θ l V s α β)
include h

theorem line (ax : Axes e t a y θ l lo up ref.r) (z : Icc lo up) (u : ℝ) (hu : u ∈ Icc α β) :
    V (ax.labelLine s z (ref.track s u)) = f (ref.ξ u) :=
  h.self_of_nhds u hu _ (ax.labelLine_coord s z _).1 (ax.labelLine_coord s z _).2

theorem germ (ax : Axes e t a y θ l lo up ref.r) (z : Icc lo up)
    (hZ : l (ax.point s z) ∈ Ioo α β) :
    ∀ᶠ x in 𝓝 (ax.point s z),
      V (graphMap e a l (planePosition l θ ref.ξ (w ∘ ref.ξ)) x) = f (ref.ξ (l x)) := by
  have clock : Tendsto θ (𝓝 (ax.point s z)) (𝓝 s) := by
    have ht := θ.continuous.tendsto (ax.point s z)
    rw [(ax.at_point s z).1] at ht
    exact ht
  filter_upwards [clock.eventually h,
    (l.continuous.tendsto (ax.point s z)).eventually (isOpen_Ioo.mem_nhds hZ)] with x hx hi
  refine hx (l x) (Ioo_subset_Icc_self hi) _ ?_ ?_
  · simp [graphMap,map_smul,ax.frame.1]
  · simp [graphMap,map_smul,ax.frame.2.1,track,planePosition]

theorem position [Fintype ι] (wave : Datum b A f w x₀) (ax : Axes e t a y θ l lo up ref.r)
    (pos : ∀ u ∈ Icc α β, 0 < deriv (ref.track s) u)
    (z : Icc lo up) (hZ : l (ax.point s z) ∈ Icc α β) :
    let x := ax.point s z
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    ψ x ∈ Icc (ref.track s α) (ref.track s β) ∧
      branchLabel e a l b (f x₀) V x (ψ x) = l x := by
  have mono : MonotoneOn (ref.track s) (Icc α β) :=
    (branch_strict (fun u _ => (ref.track_deriv wave s u).differentiableAt.hasDerivAt)
      pos).monotoneOn
  have bounds := hZ.1.trans hZ.2
  have coord : planePosition l θ ref.ξ (w ∘ ref.ξ) (ax.point s z) =
      ref.track s (l (ax.point s z)) := by rw [planePosition,(ax.at_point s z).1]; rfl
  dsimp only
  rw [coord]
  refine ⟨⟨mono (left_mem_Icc.mpr bounds) hZ hZ.1,
    mono hZ (right_mem_Icc.mpr bounds) hZ.2⟩,?_⟩
  change b.ℓ (V (ax.labelLine s z (ref.track s (l (ax.point s z)))) - f x₀) = _
  rw [h.line ax z _ hZ,(ax.at_point s z).2]
  exact ref.label _ (ax.reach z)

end TrackTrace
end Reference
end
end Cusp.SimpleWave
