import StrongContinuity

/-!
# Uniform weak convergence of the highest spatial derivatives

Take the difference of each limiting derivative and its smooth
approximation. Use the product of the index filter with the principal
filter on the time interval. Strong convergence of a lower derivative
on this filter gives weak convergence of its spatial derivative by
integration by parts. Applying a fixed continuous linear functional
then gives uniform convergence of the scalar functions of time.
-/
namespace Cusp.Reg
open Filter Set MeasureTheory Strip
open scoped ContDiff Topology

theorem uniform_on_iff_diff {X G : Type*} [NormedAddCommGroup G]
    {f : ℕ → X → G} {g : X → G} {S : Set X} :
    TendstoUniformlyOn f g atTop S ↔
    Tendsto (fun z : ℕ × X => g z.2 - f z.1 z.2) (atTop ×ˢ 𝓟 S) (𝓝 0) := by
  rw [Metric.tendstoUniformlyOn_iff,Metric.tendsto_nhds]
  simp only [eventually_prod_principal_iff,dist_eq_norm,sub_zero]

/-- The smooth rows and the limiting rows obey the same weak identities.
We subtract them before testing for convergence. -/
theorem WeakRows.sub {n : ℕ} {E κ : Type} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
    {e : κ → D} {t : κ} {N : ℕ} {lo up : Point n} {L : Point n →L[ℝ] D}
    {A B : List κ → Lp E 2 (Cell.cellVolume lo up)}
    (u : WeakRows e t N lo up L A) (v : WeakRows e t N lo up L B) :
    WeakRows e t N lo up L (fun α => A α - B α) := by
  intro j i normal hi α hα φ ψ hψ zero
  let μ := Cell.cellVolume lo up
  have diff (U V : Lp E 2 μ) (g : Icc lo up → ℝ) (hg : Continuous g) :
      (∫ z, g z * φ ((U - V) z) ∂μ) =
        (∫ z, g z * φ (U z) ∂μ) - ∫ z, g z * φ (V z) ∂μ := by
    have test : MemLp g 2 μ := hg.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have finite (W : Lp E 2 μ) : Integrable (fun z => g z * φ (W z)) μ :=
      test.integrable_mul (φ.comp_memLp' (Lp.memLp W))
    rw [← integral_sub (finite U) (finite V)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub U V] with z hz
    simp only [hz,Pi.sub_apply,map_sub,mul_sub]
  rw [diff _ _ (fun z => ψ z.val) (hψ.continuous.comp continuous_subtype_val),
    diff _ _ (fun z => fderiv ℝ ψ z.val (Pi.single j 1))
      (((hψ.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply continuous_const),
    sub_add_sub_comm,u j i normal hi α hα φ ψ hψ zero,v j i normal hi α hα φ ψ hψ zero,
    sub_self]

end Cusp.Reg

namespace Cusp.Cartesian
open Filter Set MeasureTheory Strip SimpleWave
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 3500000 in
theorem strong_uniform (N : ℕ) (lo up : Point n) (b : ℝ) (h : lo ≤ up)
    (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (J : ℝ → List (Index n) → Lp E 2 (Cell.cellVolume lo up))
    (rows : ∀ s ∈ Icc 0 b, Reg.WeakRows e none N lo up (spatial n) (J s))
    (conv : ∀ α ∈ Cell.spatialWords (none : Index n) N,
      TendstoUniformlyOn (fun i s => Reg.smoothJet e lo up (Axes.origin e none)
        (spatial n) s (V i) (sm i) α) (fun s => J s α) atTop (Icc 0 b))
    {B : ℝ} (bound : ∀ s ∈ Icc 0 b, ∀ α ∈ Cell.spatialWords (none : Index n) (N+1),
      ‖J s α‖ ≤ B)
    (closed : ∀ s ∈ Icc 0 b, ∀ α ∈ Cell.spatialWords (none : Index n) (N+1),
      Reg.InSmoothClosure lo up (J s α))
    {C : ℝ} (bounded : ∀ᶠ i in atTop, ∀ s ∈ Icc 0 b,
      ∀ α ∈ Cell.spatialWords (none : Index n) (N+1),
        ‖Reg.smoothJet e lo up (Axes.origin e none) (spatial n) s (V i) (sm i) α‖ ≤ C) :
    ∀ α ∈ Cell.spatialWords (none : Index n) (N+1), ∀ χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ,
      TendstoUniformlyOn (fun i s => χ (Reg.smoothJet e lo up (Axes.origin e none)
        (spatial n) s (V i) (sm i) α)) (fun s => χ (J s α)) atTop (Icc 0 b) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓟 (Icc 0 b)
  let U := fun i s => Reg.smoothJet e lo up (Axes.origin e none) (spatial n) s (V i) (sm i)
  let Δ := fun (z : ℕ × ℝ) α => J z.2 α - U z.1 z.2 α
  have smooth (i s) : Reg.WeakRows e none N lo up (spatial n) (U i s) :=
    Reg.weak_rows_of_jets e none N lo up (Axes.origin e none) (spatial n) s
      (fun _ => V i) (fun _ => sm i) (U i s) (fun _ _ => tendsto_const_nhds) h
  have zero : Reg.WeakRows e none N lo up (spatial n)
      (fun _ => (0 : Lp E 2 (Cell.cellVolume lo up))) := by
    simpa only [sub_self] using (smooth 0 0).sub (smooth 0 0)
  have times : ∀ᶠ z in l, z.2 ∈ Icc 0 b :=
    eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ s hs => hs)
  have small (α) (hα : α ∈ Cell.spatialWords (none : Index n) N) :
      Tendsto (fun z => Δ z α) l (𝓝 0) :=
    Reg.uniform_on_iff_diff.mp (conv α hα)
  have weak (β) (high : β ∈ Cell.spatialWords (none : Index n) (N+1))
      (χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ) :
      Tendsto (fun z => χ (Δ z β)) l (𝓝 (χ 0)) := by
    induction β using List.reverseRecOn with
    | nil =>
      exact χ.continuous.continuousAt.tendsto.comp (small [] (by simp [Cell.mem_spatialWords]))
    | append_singleton α i _ =>
      have parts := Cell.mem_spatialWords.mp high
      rw [List.length_append,List.length_singleton,List.mem_append,List.mem_singleton] at parts
      have low : α ∈ Cell.spatialWords none N :=
        Cell.mem_spatialWords.mpr ⟨Nat.le_of_succ_le_succ parts.1,(not_or.mp parts.2).1⟩
      obtain ⟨j,rfl⟩ : ∃ j, i = some j := by
        cases i with
        | none => exact ((not_or.mp parts.2).2 rfl).elim
        | some j => exact ⟨j,rfl⟩
      let β := α ++ [some j]
      have size : ∀ᶠ z in l, ‖Δ z β‖ ≤ B+C := by
        refine eventually_prod_principal_iff.mpr (bounded.mono fun i hi s hs => ?_)
        exact (norm_sub_le _ _).trans (add_le_add (bound s hs β high) (hi s hs β high))
      have approx : ∀ᶠ z in l, Reg.InSmoothClosure lo up (Δ z β) :=
        times.mono fun z hz => (closed z.2 hz β high).sub
          (Reg.inSmoothClosure_jet e lo up (Axes.origin e none) (spatial n)
            z.2 (V z.1) (sm z.1) β)
      refine Reg.weak_derivative_limit lo up j (fun z => Δ z α) (fun z => Δ z β) 0 0
        (small α low) size approx (Reg.inSmoothClosure_zero lo up) ?_
        (zero j (some j) (spatial_single j) (Option.some_ne_none _) α low) χ
      exact times.mono fun z hz => ((rows z.2 hz).sub (smooth z.1 z.2))
        j (some j) (spatial_single j) (Option.some_ne_none _) α low
  intro β high χ
  apply Reg.uniform_on_iff_diff.mpr
  simpa only [Δ,U,map_sub,map_zero] using weak β high χ

end Cusp.Cartesian
