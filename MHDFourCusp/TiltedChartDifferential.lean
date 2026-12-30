import MHDFourCusp.TiltedChartRate
import MHDFourCusp.TiltedChartMatrix
import MHDFourCusp.TiltedChartDomain

/-!
# The full space-time pole in the same development

The tested time letter is in the tilted parameter. The four columns of
the matrix are Cartesian. All points, states, derivatives and limits use
one physical graph, including at period seams.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open FullBoundary (Development Problem)
open PressureRows (Chart)
open Sobolev (poleMatrix)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {F : Point → Point} {q : Chart} {i : Family} {T ε B : ℝ}
  {G X A : Icc a b → ℝ} {Z v : Icc a b → Q} {R : Icc a b → State} {m : ℝ → ℝ}
  {K : Set Q}

def jacobian (u : Development P) (q : Chart) (F : Point → Point)
    (y : Strip.Point 2) (s : ℝ) := fderiv ℝ u.sol (physicalRay q F y s)

structure Differential (u : Development P) (q : Chart) (F : Point → Point)
    (T : ℝ) (G : Icc a b → ℝ) (i : Family) (ε B : ℝ) (Z v : Icc a b → Q) : Prop where
  jetLimit : TendstoUniformly (fun s (y : Icc a b) => jet [none] (state q ∘ F) (atLabel s y))
    v (𝓝[<] T)
  rate : ∀ y, clockFactor i*ε ≤ -(v y).2.1.1 ∧ -(v y).2.1.1 ≤ fastFactor i*ε
  remainder : ∀ s ∈ Ico 0 T, ∀ y : Icc a b,
    |q.J (F (atLabel s y))-G y + (T-s)*(v y).2.1.1| ≤ B*(T-s)^2
  singular : ∀ y : Icc a b, Tendsto (fun s => ‖jacobian u q F y s‖) (𝓝[<] T) atTop ↔ G y = 0
  finite : ∀ y, G y ≠ 0 → Tendsto (jacobian u q F y) (𝓝[<] T) (𝓝 (regularMatrix q (Z y)))
  pole : ∀ y, G y = 0 →
    Tendsto (fun s => (T-s) • jacobian u q F y s) (𝓝[<] T) (𝓝 (poleMatrix q (Z y) (v y))) ∧
    poleMatrix q (Z y) (v y) ≠ 0 ∧
    Module.finrank ℝ (LinearMap.range (poleMatrix q (Z y) (v y)).toLinearMap) = 1

theorem DomainTrace.differential (h : DomainTrace u q F T G X Z R A)
    (hT : 0 < T) (he : 0 < ε) (hb : 0 ≤ B)
    (last : LastSpacing i ε 0 T (fun s (y : Icc a b) => q.J (F (atLabel s y))) m G)
    (hk : IsCompact K) (reg : ∀ z ∈ K, (symbols q.e).RegularAt z)
    (smooth : ∀ s ∈ Ico 0 T, ∀ y : Icc a b,
      Smooth q (F (atLabel s y)) ∧ state q (F (atLabel s y)) ∈ K)
    (near : ∀ s ∈ Ico 0 T, ∀ y : Icc a b, ContDiffAt ℝ ∞ (state q ∘ F) (atLabel s y))
    (hv : TendstoUniformly
      (fun s (y : Icc a b) => jet [none] (state q ∘ F) (atLabel s y)) v (𝓝[<] T))
    (err : ∀ s ∈ Ico 0 T, ∀ y : Icc a b,
      ‖v y - jet [none] (state q ∘ F) (atLabel s y)‖ ≤ B*(T-s)) :
    Differential u q F T G i ε B Z v := by
  have time := time_trace (q := q) (F := F) last hT he hb near hv err
  let p := fun (y : Icc a b) s => F (atLabel s y)
  have hs (y) : ∀ᶠ s in 𝓝[<] T, Smooth q (p y s) := by
    filter_upwards [Ico_mem_nhdsLT hT] with s h' using (smooth s h' y).1
  have hw (y) : Tendsto (fun s => state q (p y s)) (𝓝[<] T) (𝓝 (Z y)) := h.packed.tendsto_at y
  have spec (y) : (symbols q.e).RegularAt (Z y) := by
    apply reg _ (hk.isClosed.mem_of_tendsto (hw y) ?_)
    filter_upwards [Ico_mem_nhdsLT hT] with s h' using (smooth s h' y).2
  have eq (y : Icc a b) : (fun s => fderiv ℝ q.u (q.graph (p y s))) =ᶠ[𝓝[<] T]
      jacobian u q F y := by
    filter_upwards [Ico_mem_nhdsLT hT] with s h' using (h.inside s h' y).2.1.fderiv_eq
  refine ⟨hv,fun y => ⟨(time y).2.2.2.1,(time y).2.2.2.2.1⟩,
    fun s h' y => (time y).2.2.2.2.2 s h',?_,?_,?_⟩
  · intro y
    rw [← h.spacing y,← matrix_diverges_iff (hs y) (hw y) (spec y)]
    exact tendsto_congr' ((eq y).symm.fun_comp norm)
  · intro y hy
    exact (finite_matrix (hs y) (hw y) (spec y) (by rwa [h.spacing])).congr' (eq y)
  · intro y hy
    obtain ⟨hd,lim,neg,_⟩ := time y
    obtain ⟨hl,nz⟩ := matrix_residue (v := v y) (hs y) (hw y) (spec y)
      ((h.spacing y).trans hy) hd lim neg
    exact ⟨hl.congr' ((eq y).mono fun s h' => congrArg ((T-s) • ·) h'),nz,matrix_rank_one nz⟩

/-- Convert the pole to the physical time difference along a section
with fixed positive lapse. The physical-time coefficient is nonzero. -/
theorem Differential.physical_time (h : Differential u q F T G i ε B Z v)
    {y : Icc a b} (hy : G y = 0) {τ g : ℝ} (hg : 0 < g)
    (stamp : ∀ s ∈ Ico 0 T, Cartesian.time 2 (physicalRay q F y s) = τ + s*g)
    (hT : 0 < T) :
    Tendsto (fun s => (τ+T*g - Cartesian.time 2 (physicalRay q F y s)) • jacobian u q F y s)
      (𝓝[<] T) (𝓝 (g • poleMatrix q (Z y) (v y))) ∧ g • poleMatrix q (Z y) (v y) ≠ 0 := by
  obtain ⟨lim,nz,_⟩ := h.pole y hy
  refine ⟨(lim.const_smul g).congr' ?_,smul_ne_zero hg.ne' nz⟩
  filter_upwards [Ico_mem_nhdsLT hT] with s hs
  rw [stamp s hs,smul_smul,show g*(T-s) = τ+T*g-(τ+s*g) by ring]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
