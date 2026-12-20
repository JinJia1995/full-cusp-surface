import LevelInterval

/-!
# Physical data before constructing the graph

The prefix solutions, their Cauchy data and the exterior comparison
are specified in physical variables. Once the inverse has been constructed,
the only geometric input for the central region is coverage by its image.
-/
namespace Cusp.StripNorm
open Set Filter Frame Weights Chain Entry FromGraph MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {κ ι E : Type} {D Ω Z : Type*} [Fintype ι]
  [Fintype κ] [DecidableEq κ] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

structure NativeRun (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (A : E → E →L[ℝ] E) (period : ι → D) (t₀ T Tmax : ℝ)
    (W : Ico t₀ T → D → E) (d : ℕ) (K : Set (Q ι E)) (m : Measure Z) (n : ℕ)
    (initial U : D → E) where
  Y : Ico t₀ T → Z → D
  center : Ico t₀ T → Set Z
  base : D → E
  outer : Set E
  domain : Set E
  L : ℝ
  bounded : 0 ≤ L
  compact : IsCompact outer
  safe : Prod.fst '' K ∪ outer ⊆ domain
  measurable : ∀ v, MeasurableSet (center v)
  finite : ∀ v, m (center v) < ⊤
  volume : ∀ v, m.real (center v) ≤ L
  outside : ∀ v, ∀ z ∉ center v, Reg.Related κ n (W v) U (Y v z)
  profile : ∀ v, ∀ z ∈ center v, ∀ α ∈ Cell.spatialWords t (2*sob d+2),
    ‖mixed e α base (Y v z)‖ ≤ L
  regular : ∀ v, Integrable (fun z =>
    spatialDensity e t (2*sob d+1) (W v) base (Y v z)) m
  slices : ℝ → Z → D
  range_aux : ∀ s ∈ Icc t₀ Tmax, ∀ z, U (slices s z) ∈ outer
  aux_finite : ∀ s ∈ Icc t₀ Tmax, Integrable (fun z =>
    spatialDensity e t (2*sob d+1) U base (slices s z)) m
  aux_cont : ContinuousOn (fun s => ∫ z, spatialDensity e t (2*sob d+1)
    U base (slices s z) ∂m) (Icc t₀ Tmax)
  chart : ∀ v : Ico t₀ T, slices v = Y v
  clock : D → ℝ
  continuous : Continuous clock
  read : ∀ τ z, clock (slices τ z) = τ
  periodic : ∀ i, Function.Periodic clock (period i)
  solution : ∀ v : Ico t₀ T, CauchyStep e t a y b A period domain slices t₀ v
    (fun z => initial (slices t₀ z)) (W v)
  maximal : ∀ w : ℝ, t₀ ≤ w → w ≤ Tmax → ∀ U : D → E,
    CauchyStep e t a y b A period domain slices t₀ w (fun z => initial (slices t₀ z)) U → w ≤ T
  /-- The local solution is based at v. Comparison domains based at v
  must cover a neighborhood of one slice in the common interval. -/
  local_time : ∀ H : Set E, IsCompact H → H ⊆ domain →
    ∀ M : ℝ, 0 ≤ M → ∃ τ : ℝ, 0 < τ ∧ ∀ v : Ico t₀ T,
      (∀ z, (W v) (Y v z) ∈ H) →
      (∫ z, spatialDensity e t (2*sob d+1) (W v) base (Y v z) ∂m) ≤ M →
      ∃ U : D → E, ContDiff ℝ ∞ U ∧
        CauchyStep e t a y b A period domain slices v
          (min Tmax ((v : ℝ)+τ)) (fun z => (W v) (Y v z)) U ∧
        ∃ r : Ico t₀ T, ∃ s : ℝ, (v : ℝ) < s ∧ s < (r : ℝ) ∧
          s < min Tmax ((v : ℝ)+τ) ∧
          ∀ z, ∀ᶠ x in 𝓝 (slices s z), ∃ p : Reg.ConeDomain κ n (W r) U,
            p.contains x ∧ ∀ i ∈ Icc p.lo p.up, ∃ q Δ, p.o p.a + p.L i = slices v q + Δ ∧
              Function.Periodic (W r) Δ ∧ Function.Periodic U Δ

variable [DecidableEq ι] {e : κ → D} {t a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ}
  {K : Set (Q ι E)} {t₀ T Tmax : ℝ} {r : D → Q ι E} {X : ℝ → Ω → D}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D}
  {d n : ℕ} {m : Measure Z} {initial U : D → E} {W : Ico t₀ T → D → E}

/-- Transfer the physical bounds and the restart hypotheses to the
constructed graph intervals without changing the Cauchy data. -/
def NativeRun.toRun
    (h : NativeRun e t a y b A period t₀ T Tmax W d K m n initial U)
    (g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
    (hU : ∀ v, (g v).U = W v)
    (smooth : ∀ v, ContDiff ℝ ∞ (W v))
    (past : ∀ v r : Ico t₀ T, (r : ℝ) ≤ (v : ℝ) → ∀ z, W v (h.Y r z) = W r (h.Y r z))
    (cover : ∀ v, ∀ z ∈ h.center v, ∃ p, graphMap e a l (g v).φ (X v p) = h.Y v z) :
    PhysicalRun g d K m n initial U where
  Y := h.Y
  center := h.center
  base := h.base
  outer := h.outer
  domain := h.domain
  L := h.L
  bounded := h.bounded
  compact := h.compact
  safe := h.safe
  smooth v _ := by
    rw [hU v]
    exact (smooth v).contDiffAt
  measurable := h.measurable
  finite := h.finite
  volume := h.volume
  cover := cover
  original v := by rw [hU v]; exact smooth v
  outside v := by rw [hU v]; exact h.outside v
  profile := h.profile
  regular v := by rw [hU v]; exact h.regular v
  slices := h.slices
  range_aux := h.range_aux
  aux_finite := h.aux_finite
  aux_cont := h.aux_cont
  chart := h.chart
  past v r := by rw [hU v,hU r]; exact past v r
  clock := h.clock
  continuous := h.continuous
  read := h.read
  periodic := h.periodic
  solution v := by rw [hU v]; exact h.solution v
  maximal := h.maximal
  local_time := by
    have eq : W = fun v => (g v).U := funext fun v => (hU v).symm
    subst W
    exact h.local_time

end
end Cusp.StripNorm
