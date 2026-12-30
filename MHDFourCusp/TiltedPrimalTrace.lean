import MHDFourCusp.TiltedCutSobolev

/-! The raw physical state and position already have unweighted squares
in the base density. Recover their low fixed-clock words before inverting
the spatial coordinate of the cut. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Box event)
open PressureRows (Chart)
open Recovery.Product (pulledScaledDensity pulledScaledRaw pulledStateJet pulledPositionJet)
open scoped ContDiff

private abbrev Geom := Normal.Geometry (Fin 2)
private abbrev Res := Normal.State (Fin 2) State

def traceState : Q →L[ℝ] Q :=
  (ContinuousLinearMap.fst ℝ State (Geom × Res)).prod 0

def tracePosition : ℝ →L[ℝ] Q :=
  (0 : ℝ →L[ℝ] State).prod
    (((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (Fin 2 → ℝ))).prod
      (0 : ℝ →L[ℝ] Res))

def primalTrace (q : Chart) (F : Point → Point) (x : Point) : Q :=
  traceState (state q (F x)) + tracePosition (q.Φ (F x))

theorem primalTrace_jet {q : Chart} {F : Point → Point} {x : Point}
    (hS : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hX : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) (α : Word) :
    jet α (primalTrace q F) x =
      traceState (pulledStateJet q F α x) + tracePosition (pulledPositionJet q F α x) := by
  unfold primalTrace pulledStateJet pulledPositionJet
  change jet α (fun z => (traceState ∘ state q ∘ F) z + (tracePosition ∘ q.Φ ∘ F) z) x = _
  rw [jet_add (traceState.contDiff.contDiffAt.comp x hS)
    (tracePosition.contDiff.contDiffAt.comp x hX) α]
  exact congrArg₂ (·+·) (jet_linear hS traceState α) (jet_linear hX tracePosition α)

private theorem trace_pair_sq (ε : ℝ) (w : Q) (p : ℝ) :
    ‖traceState w + tracePosition p‖^2 ≤ StripNorm.base (SmallDensity.scaled ε w) p := by
  have he : traceState w + tracePosition p = (w.1, (p,0),0) := by
    change (w.1,(0 : Geom),(0 : Res)) + ((0 : State),(p,0),(0 : Res)) = _
    simp
  have hnorm : ‖traceState w + tracePosition p‖ = max ‖w.1‖ |p| := by
    rw [he]
    simp [Prod.norm_def,Real.norm_eq_abs]
  have ha : 0 ≤ Equivalence.sq ((SmallDensity.scaled ε w).2.1.2) :=
    Equivalence.sq_nonnegative _
  rw [hnorm]
  change max ‖w.1‖ |p| ^ 2 ≤ ‖w.1‖^2 + p^2 +
    (SmallDensity.scaled ε w).2.1.1^2 + Equivalence.sq (SmallDensity.scaled ε w).2.1.2
  rcases le_total ‖w.1‖ |p| with h | h
  · rw [max_eq_right h,sq_abs]
    linarith only [sq_nonneg ‖w.1‖,sq_nonneg (SmallDensity.scaled ε w).2.1.1,ha]
  · rw [max_eq_left h]
    linarith only [sq_nonneg p,sq_nonneg (SmallDensity.scaled ε w).2.1.1,ha]

/-- This is unweighted even though the full residual is controlled
only after multiplying by a square root of the spacing. -/
theorem cut_primal_word_density (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (ε m : ℝ)
    (hm : 0 < m) (hJ : 0 ≤ q.J (F x))
    (ha : 0 < α.length) (h16 : α.length ≤ 16) (hN : α.length ≤ N)
    (hS : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hX : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) :
    ‖jet α (primalTrace q F) x‖^2 ≤ pulledScaledDensity q F ε N m x := by
  have hp : Recovery.Product.power α = 0 := by
    have hα : (α.length : ℝ) ≤ 16 := by exact_mod_cast h16
    rw [Recovery.Product.power_eq,max_eq_left]
    linarith only [Recovery.Product.degree_hi α,hα]
  have hterm := Finset.single_le_sum
    (f := fun β => m^(2 * Recovery.Product.power β) * pulledScaledRaw q F ε N β x)
    (fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ)))
    (Recovery.Product.positive_mem ha hN)
  dsimp only at hterm
  rw [hp,mul_zero,Real.rpow_zero,one_mul] at hterm
  rw [primalTrace_jet hS hX]
  exact ((trace_pair_sq ε _ _).trans (StripNorm.base_le _ _ hJ)).trans hterm

private theorem primal_jet_append (α β : Word) (f : Point → Q) :
    jet (α++β) f = jet β (jet α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih => rw [List.cons_append,jet_cons,jet_cons,ih]

/-- The physical state and position words on a fixed cut are bounded by
its energy without an inverse power of the minimum spacing or amplitude.
Only reconstruction in Cartesian position subsequently spends that
positive minimum. -/
theorem cut_primal_from_scaled_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (F : Point → Point) (s m ε : ℝ) (N : ℕ) (U : Set Point) (β : Word),
      0 < m → 16 ≤ N → 0 < β.length → β.length ≤ 14 →
      (∀ z : Cell b, 0 ≤ q.J (F (event s z))) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) →
      ContDiffOn ℝ ∞ (state q ∘ F) U → ContDiffOn ℝ ∞ (q.Φ ∘ F) U →
      Integrable (fun z : Cell b => pulledScaledDensity q F ε N m (event s z))
        (Cusp.Cell.cellVolume b.lo b.hi) →
      ∀ z : Cell b, ‖jet β (primalTrace q F) (event s z)‖ ≤
        C * Real.sqrt (∫ y : Cell b, pulledScaledDensity q F ε N m (event s y)
          ∂Cusp.Cell.cellVolume b.lo b.hi) := by
  obtain ⟨C,hC,embed⟩ := cut_minimum_weighted_sobolev b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m ε N U β hm hN hβ h14 hj ho hcut hs hX hInt z
  let L := fun y : Cell b => event s y
  have hL : Continuous L := Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  let z₀ : Cell b := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
  have hP : ContDiffOn ℝ ∞ (primalTrace q F) U :=
    (traceState.contDiff.comp_contDiffOn hs).add (tracePosition.contDiff.comp_contDiffOn hX)
  obtain ⟨f,hf,hEq⟩ := extend_smooth_near_compact (primalTrace q F)
    (isCompact_range hL) ⟨L z₀,⟨z₀,rfl⟩⟩ ho (by rintro _ ⟨y,rfl⟩; exact hcut y) hP
  have hfβ : ContDiff ℝ ∞ (jet β f) :=
    contDiff_iff_contDiffAt.mpr fun _ => jet_smooth hf.contDiffAt β
  have he (α : Word) (y : Cell b) :
      jet α (jet β f) (event s y) = jet (β++α) (primalTrace q F) (event s y) := by
    rw [← primal_jet_append]
    exact (jet_congr (hEq (L y) ⟨y,rfl⟩) (β++α)).self_of_nhds
  rw [← (by simpa only [List.append_nil] using he [] z :
    jet β f (event s z) = jet β (primalTrace q F) (event s z))]
  have hp := embed s 1 _ (fun _ => 1) (jet β f) (by norm_num) (fun _ => le_rfl) hfβ
    (fun α hall _ => by
      let μ := Cusp.Cell.cellVolume b.lo b.hi
      have hi : Integrable (fun y : Cell b => ‖jet α (jet β f) (L y)‖^2) μ :=
        ((Composition.smooth Cartesian.e α hfβ).continuous.comp hL).norm.pow 2
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [one_mul]
      refine ⟨hi,integral_mono hi hInt (fun y => ?_)⟩
      change ‖jet α (jet β f) (event s y)‖^2 ≤ _
      rw [he]
      exact cut_primal_word_density q F (event s y) (β++α) N ε m hm (hj y)
        (by simp; omega) (by simp; omega) (by simp; omega)
        (hs.contDiffAt (ho.mem_nhds (hcut y))) (hX.contDiffAt (ho.mem_nhds (hcut y)))) z
  simpa only [Real.sqrt_one,one_mul] using hp

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_primal_word_density
#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_primal_from_scaled_energy

