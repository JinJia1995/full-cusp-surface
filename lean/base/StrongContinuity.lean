import CartesianAxes
import StrongRows
import StrongCriterion
import StrongSeparate

/-!
# Weak time continuity of the highest spatial derivatives

At a fixed time s, every weak limit of a bounded derivative of order N+1
has the same action on test functions as the derivative at s. Indeed,
integration by parts moves one derivative onto the test function and leaves
a derivative of order N, which is strongly continuous in time. Separation
of the test functions on the closed space of approximable rows gives
uniqueness of the weak limit, also at the endpoints of the time interval.
-/
namespace Cusp.Reg
open Filter Set MeasureTheory Strip
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 2000000 in
theorem weak_derivative_limit {ι : Type} {l : Filter ι} (lo up : Point n) (j : Fin (n+1))
    (U V : ι → Lp E 2 (Cell.cellVolume lo up)) (u v : Lp E 2 (Cell.cellVolume lo up))
    (cont : Tendsto U l (𝓝 u)) {B : ℝ} (bound : ∀ᶠ i in l, ‖V i‖ ≤ B)
    (closed : ∀ᶠ i in l, InSmoothClosure lo up (V i))
    (closed' : InSmoothClosure lo up v)
    (row : ∀ᶠ i in l, ∀ φ : E →L[ℝ] ℝ, ∀ ψ : Point n → ℝ, ContDiff ℝ 1 ψ →
      (∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → ψ z = 0) →
      (∫ z, ψ z.val * φ (V i z) ∂Cell.cellVolume lo up) +
      (∫ z, fderiv ℝ ψ z.val (Pi.single j 1) * φ (U i z) ∂Cell.cellVolume lo up) = 0)
    (row' : ∀ φ : E →L[ℝ] ℝ, ∀ ψ : Point n → ℝ, ContDiff ℝ 1 ψ →
      (∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → ψ z = 0) →
      (∫ z, ψ z.val * φ (v z) ∂Cell.cellVolume lo up) +
      (∫ z, fderiv ℝ ψ z.val (Pi.single j 1) * φ (u z) ∂Cell.cellVolume lo up) = 0) :
    ∀ χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ,
      Tendsto (fun i => χ (V i)) l (𝓝 (χ v)) := by
  have test (g : Icc lo up → ℝ) (hg : Continuous g) : MemLp g 2 (Cell.cellVolume lo up) :=
    hg.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  apply weak_criterion V v bound
  intro w p hp lim
  have hw := InSmoothClosure.limit (u := V) (l := (p : Filter ι)) (closed.filter_mono hp) lim
  apply hw.separate closed' j
  intro φ ψ hψ zero
  have first := weak_l2_pair (u := V) lim φ
    (test (fun z => ψ z.val) (hψ.continuous.comp continuous_subtype_val))
  have second := weak_l2_pair (u := U) (v := u) (l := (p : Filter ι))
    (fun χ => χ.continuous.continuousAt.tendsto.comp (cont.mono_left hp)) φ
    (test (fun z => fderiv ℝ ψ z.val (Pi.single j 1))
      (((hψ.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply continuous_const))
  have identity := (row.filter_mono hp).mono fun _ h => h φ ψ hψ zero
  have vanishes := tendsto_nhds_unique_of_eventuallyEq (first.add second)
    (tendsto_const_nhds (x := 0)) identity
  exact add_right_cancel (vanishes.trans (row' φ ψ hψ zero).symm)

end Cusp.Reg

namespace Cusp.Cartesian
open Filter Set MeasureTheory Strip
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 2000000 in
theorem strong_continuity (N : ℕ) (lo up : Point n) (b : ℝ)
    (J : ℝ → List (Index n) → Lp E 2 (Cell.cellVolume lo up))
    (rows : ∀ s ∈ Icc 0 b, Reg.WeakRows e none N lo up (spatial n) (J s))
    (cont : ∀ α ∈ Cell.spatialWords (none : Index n) N,
      ContinuousOn (fun s => J s α) (Icc 0 b))
    {B : ℝ} (bound : ∀ s ∈ Icc 0 b, ∀ α ∈ Cell.spatialWords (none : Index n) (N+1),
      ‖J s α‖ ≤ B)
    (closed : ∀ s ∈ Icc 0 b, ∀ α ∈ Cell.spatialWords (none : Index n) (N+1),
      Reg.InSmoothClosure lo up (J s α)) :
    ∀ β ∈ Cell.spatialWords (none : Index n) (N+1), ∀ χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ,
      ContinuousOn (fun s => χ (J s β)) (Icc 0 b) := by
  intro β
  induction β using List.reverseRecOn with
  | nil =>
    intro _ χ
    exact χ.continuous.comp_continuousOn (cont [] (by simp [Cell.mem_spatialWords]))
  | append_singleton α i _ =>
    intro high χ s hs
    have parts := Cell.mem_spatialWords.mp high
    rw [List.length_append,List.length_singleton,List.mem_append,List.mem_singleton] at parts
    have low : α ∈ Cell.spatialWords none N :=
      Cell.mem_spatialWords.mpr ⟨Nat.le_of_succ_le_succ parts.1,(not_or.mp parts.2).1⟩
    obtain ⟨j,rfl⟩ : ∃ j, i = some j := by
      cases i with
      | none => exact ((not_or.mp parts.2).2 rfl).elim
      | some j => exact ⟨j,rfl⟩
    let β := α ++ [some j]
    have near : ∀ᶠ t in 𝓝[Icc 0 b] s, t ∈ Icc 0 b := self_mem_nhdsWithin
    have formula (t) (ht : t ∈ Icc 0 b) :=
      rows t ht j (some j) (spatial_single j) (Option.some_ne_none _) α low
    exact Reg.weak_derivative_limit lo up j (fun t => J t α) (fun t => J t β)
      (J s α) (J s β) (cont α low s hs).tendsto (near.mono fun t ht => bound t ht β high)
      (near.mono fun t ht => closed t ht β high) (closed s hs β high)
      (near.mono formula) (formula s hs) χ

end Cusp.Cartesian
