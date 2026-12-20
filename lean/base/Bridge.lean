import Bundle
import OpenGap
import NormalEstimate

/-!
# Recovering a normal derivative directly from graph equations

The compact set is used twice. It bounds the unscaled entries and
permits smooth extension from the open domain of the inverse.
Neither operation differentiates the quantitative lower bound.
-/
namespace Cusp.NormalRows
open Column Normal Frame
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory Slice Weights
variable {D T Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [DecidableEq κ] {μ : Measure Ω} [IsFiniteMeasure μ] {P : Family T Ω}
  {d N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : T → Ω → D} {u v : T → D → Q ι E} {K U : Set (Q ι E)}
  {C : ℝ} {α : List κ}
  {c : Q ι E → Coeff ι E} {m : Q ι E → Model ι E}

variable (L : State ι E →L[ℝ] ℝ)

/- Separate the J-weighted state columns from the spatial geometry columns. -/
omit [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    [IsFiniteMeasure μ] [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem split_entries {A : Index ι E → Q ι E → ℝ} {B : ℝ}
    (hy : ∀ i, y i ≠ t) (here : ∀ s z, u s (X s z) ∈ K)
    (hJ : ∀ s z, (c (u s (X s z))).J = P.J s z)
    (he : ∀ j z, z ∈ K → A j =ᶠ[𝓝 z] entry c L j)
    (hb : ∀ j z, z ∈ K → ‖base c L j z‖ ≤ B) (j : Index ι E) :
    (∀ s z, ‖A j (u s (X s z))‖ ≤ B * P.J s z) ∨
      (dir t y j ≠ t ∧ (∀ s z, ‖A j (u s (X s z))‖ ≤ B) ∧
        ∀ w, component j (πH ι E w) = 0) := by
  have hs (k : Index ι E) (s : T) (z : Ω) :
      ‖(c (u s (X s z))).J * base c L k (u s (X s z))‖ ≤ B * P.J s z := by
    have hpos := (P.pos s).le.trans (P.lo s z)
    rw [norm_mul, hJ, Real.norm_eq_abs, abs_of_nonneg hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb k _ (here s z)) hpos
  rcases j with k | (k | k)
  · left
    intro s z
    rw [(he _ _ (here s z)).eq_of_nhds]
    exact hs (.inl k) s z
  · left
    intro s z
    rw [(he _ _ (here s z)).eq_of_nhds]
    exact hs (.inr (.inl k)) s z
  · refine Or.inr ⟨hy k.1, ?_, grow_πH k.2⟩
    intro s z
    rw [(he _ _ (here s z)).eq_of_nhds]
    exact hb (.inr (.inr k)) _ (here s z)

set_option maxHeartbeats 1400000 in
theorem recovered (h : Composition.Data μ P d N e t X u v K C)
    (ho : IsOpen U) (hku : K ⊆ U) (hs : ∀ z ∈ U, SmoothAt c m z)
    (hg : ∀ z ∈ K, Gap (c z))
    (hy : ∀ i, y i ≠ t) (hJ : ∀ s z, (c (u s (X s z))).J = P.J s z)
    (hr : ∀ s z, ∀ᶠ w in 𝓝 (X s z), OnGraph e t a y c m (u s) (v s) w)
    (htop : 2*s₀ d ≤ (N : ℝ)) (hn : α.length = N)
    (hgeo : ∀ β : List κ, β.length = N → Composition.Geometry μ P d e t X u v β (πH ι E)) :
    Composition.Recovered μ P d e t a X u v α (L.comp (H ι E)) := by
  obtain ⟨V,hoV,hkv,hvu,hinv⟩ := openGap ho hku hs hg
  have hsv : ∀ z ∈ V, SmoothAt c m z := fun z hz => hs z (hvu hz)
  obtain ⟨A,hA,hea⟩ := Localize.extend_family h.comp hoV hkv (entry_on L hsv hinv)
  obtain ⟨f,hf,hef⟩ := Localize.extend h.comp hoV hkv (forcing_on L hsv hinv)
  obtain ⟨B,hB,hb⟩ := base_bound L h.comp (fun z hz => hs z (hku hz)) hg
  refine h.recovered a (L.comp (H ι E)) (dir (E := E) t y) hA component hf
    (πH ι E) hB ?_ htop hn hgeo (split_entries L hy h.here hJ hea hb)
  intro s z
  have hv : ∀ᶠ w in 𝓝 (X s z), u s w ∈ V :=
    (h.state s).continuous.continuousAt.preimage_mem_nhds (hoV.mem_nhds (hkv (h.here s z)))
  exact equation L (hr s z) (hv.mono fun _ hw => hinv _ hw)
    (h.state s) (h.ref s) (h.here s z) (h.there s z) hea hef

end
end Cusp.NormalRows
