import TerminalReverseCartesian
import LevelStability

namespace Cusp.Cartesian

open Set Filter SimpleWave Strip Chain StripNorm
open Cusp.TerminalUpgrade
open scoped Topology ContDiff BigOperators

noncomputable def spatialGradSize {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Space n → E) (x : Space n) : ℝ :=
  ∑ j : Fin (n+1), ‖directional e (some j) V x‖

theorem spatialGradSize_periodic {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Space n → E} {Δ : Space n} (per : Function.Periodic V Δ) :
    Function.Periodic (spatialGradSize V) Δ := by
  intro x
  simp only [spatialGradSize]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg norm (Reg.level_periodic_word per e [some j] x)

theorem spatialGradSize_ge_longitudinal {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : Space n → E) (x : Space n) :
    ‖directional e (some 0) V x‖ ≤ spatialGradSize V x := by
  exact Finset.single_le_sum (f := fun j : Fin (n+1) => ‖directional e (some j) V x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ 0)

theorem periodic_physicalGradientSingular {n : ℕ} (period : Fin n → ℝ)
    (m : Fin n → ℤ) {g : Space n → ℝ}
    (per : Function.Periodic g (latticeShift period m)) {T : ℝ} {x : Space n}
    (source : PhysicalGradientSingular (time n) g T x) :
    PhysicalGradientSingular (time n) g T (x + latticeShift period m) := by
  intro r hr δ hδ B
  obtain ⟨y,hy,ht,hg⟩ := source r hr δ hδ B
  refine ⟨y + latticeShift period m,?_,?_,?_⟩
  · simpa only [dist_add_right] using hy
  · simpa only [map_add,show time n (latticeShift period m) = 0 from latticeShift_time period m,
      add_zero] using ht
  · rwa [per]

variable {n k N : ℕ} {R L : ℝ} {period : Fin n → ℝ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

theorem exterior_spatialGradSize (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (prof : Branch.Profile A f w x₀ Ω)
    {aux : Reg.Region e none (Axes.origin e none) (axes hr period hp).L E k N L}
    {data V : Space n → E} {U F Y : ℕ → Space n → E} {Tᵢ : ℕ → ℝ}
    {t₀ T Tmax p d Dext : ℝ} {H : Set E}
    (sol : ClassicalLimit (axes hr period hp) aux (cylinderVolume hr period hp) data
      (fun i => Reg.full (time n) t₀ (U i) (F i)) T V)
    (hs : 0 ≤ t₀) (hmax : T ≤ Tmax) (lim : Tendsto Tᵢ atTop (𝓝 T))
    (hy : ∀ i, ContDiff ℝ ∞ (Y i))
    (hper : ∀ i j, Function.Periodic (Y i) ((axes hr period hp).period j))
    (hbound : ∀ i v, v ∈ Icc t₀ Tmax →
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (Y i) v Dext)
    (hfar : ∀ i x, time n x ∈ Ico t₀ (Tᵢ i) → 2*d < |longitudinal n x-p| →
      F i =ᶠ[𝓝 x] Y i) :
    ∀ a > 0, ∃ B : ℝ, ∀ x, time n x ∈ Ioo t₀ T →
      |longitudinal n x| ≤ a → 2*d < |longitudinal n x-p| →
      spatialGradSize V x ≤ B := by
  intro a ha
  obtain ⟨B,_,bound⟩ := exterior_spatial_bound hr hp prof sol hs hmax lim hy hper hbound hfar a ha
  refine ⟨(n+1:ℝ)*B,?_⟩
  intro x ht hx hp'
  calc
    spatialGradSize V x ≤ ∑ _ : Fin (n+1), B :=
      Finset.sum_le_sum (fun j _ => bound x ht hx hp' j)
    _ = (n+1:ℝ)*B := by simp

end Cusp.Cartesian

#print axioms Cusp.Cartesian.spatialGradSize_periodic
#print axioms Cusp.Cartesian.exterior_spatialGradSize
#print axioms Cusp.Cartesian.periodic_physicalGradientSingular

namespace Cusp.Cartesian
open Set Filter SimpleWave Strip
open scoped Topology

/-- Transverse translation leaves the whole longitudinal left trace
unchanged. In particular its signed expansion is valid on every lift. -/
theorem left_trace_lattice_translate
    {n : ℕ} {E : Type} [TopologicalSpace E] {V : Space n → E}
    {R : ℝ} (hr : 0 < R) {period : Fin n → ℝ} (hp : ∀ i, 0 < period i)
    (per : ∀ i, Function.Periodic V ((axes hr period hp).period i))
    (z : Icc (lower R) (upper R period)) (m : Fin n → ℤ)
    {T p : ℝ} {L : E}
    (trace : Tendsto (fun s => V ((axes hr period hp).labelLine s z p)) (𝓝[<] T) (𝓝 L)) :
    Tendsto (fun s => V ((axes hr period hp).labelLine s z p + latticeShift period m))
      (𝓝[<] T) (𝓝 L) := by
  exact trace.congr' (Filter.Eventually.of_forall fun s =>
    (latticeShift_periodic hr hp per m ((axes hr period hp).labelLine s z p)).symm)

end Cusp.Cartesian

#print axioms Cusp.Cartesian.left_trace_lattice_translate
