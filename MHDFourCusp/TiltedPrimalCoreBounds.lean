import MHDFourCusp.TiltedPrimalTrace
import MHDFourCusp.TiltedCoreTrace

/-! The unweighted part of the density supplies the two inputs to
the core trace recovery. The zeroth-order values are bounded
separately; the positive-word energy does not contain them. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter MeasureTheory
open PressureEnergy (Box event)
open PressureRows (Chart)
open Ordinary (Bound SmoothJetBound)
open Recovery.Product (pulledScaledDensity)
open scoped ContDiff

private def Uproj : Q →L[ℝ] State := ContinuousLinearMap.fst ℝ State _
private def Xproj : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ State _))

private theorem primal_U (q : Chart) (F : Point → Point) (x : Point) :
    Uproj (primalTrace q F x) = q.U (F x) := by
  simp [Uproj,primalTrace,traceState,tracePosition,state,pack,Chart.data]
private theorem primal_X (q : Chart) (F : Point → Point) (x : Point) :
    Xproj (primalTrace q F x) = q.Φ (F x) := by
  simp [Xproj,primalTrace,traceState,tracePosition]

theorem cut_primal_smooth_bounds {I : Type} (b : Box) (hwidth : b.lo 0 < b.hi 0)
    (q : I → Chart) (F : I → Point → Point) (U : I → Set Point)
    (s m ε : I → ℝ) (y : I → Cell b) (N k : ℕ) (E : ℝ)
    (hk : k ≤ 14) (hN : 16 ≤ N) (hm : ∀ p, 0 < m p) (hE : 0 ≤ E)
    (hj : ∀ p (v : Cell b), 0 ≤ (q p).J (F p (event (s p) v)))
    (ho : ∀ p, IsOpen (U p)) (hwin : ∀ p (v : Cell b), event (s p) v ∈ U p)
    (hState : ∀ p, ContDiffOn ℝ ∞ (state (q p) ∘ F p) (U p))
    (hPosition : ∀ p, ContDiffOn ℝ ∞ ((q p).Φ ∘ F p) (U p))
    (hInt : ∀ p, Integrable
      (fun v : Cell b => pulledScaledDensity (q p) (F p) (ε p) N (m p) (event (s p) v))
      (Cusp.Cell.cellVolume b.lo b.hi))
    (hEnergy : ∀ p, (∫ v : Cell b,
      pulledScaledDensity (q p) (F p) (ε p) N (m p) (event (s p) v)
      ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E)
    (hU₀ : Bound (fun p => (q p).U (F p (event (s p) (y p)))))
    (hX₀ : Bound (fun p => (q p).Φ (F p (event (s p) (y p))))) :
    SmoothJetBound (fun p => event (s p) (y p)) k (fun p => (q p).U ∘ F p) ∧
    SmoothJetBound (fun p => event (s p) (y p)) k (fun p => (q p).Φ ∘ F p) := by
  let z := fun p => event (s p) (y p)
  have hS (p : I) : ContDiffAt ℝ ∞ (state (q p) ∘ F p) (z p) :=
    (hState p).contDiffAt ((ho p).mem_nhds (hwin p (y p)))
  have hX (p : I) : ContDiffAt ℝ ∞ ((q p).Φ ∘ F p) (z p) :=
    (hPosition p).contDiffAt ((ho p).mem_nhds (hwin p (y p)))
  have hP (p : I) : ContDiffAt ℝ ∞ (primalTrace (q p) (F p)) (z p) :=
    (traceState.contDiff.contDiffAt.comp _ (hS p)).add
      (tracePosition.contDiff.contDiffAt.comp _ (hX p))
  obtain ⟨C,hC,h⟩ := cut_primal_from_scaled_energy b hwidth
  have hb (α : Word) (ha : 0 < α.length) (ha' : α.length ≤ k) :
      Bound (fun p => jet α (primalTrace (q p) (F p)) (z p)) := by
    refine ⟨C * Real.sqrt E,mul_nonneg hC (Real.sqrt_nonneg _),fun p => ?_⟩
    exact (h (q p) (F p) (s p) (m p) (ε p) N (U p) α (hm p) hN ha (ha'.trans hk)
      (hj p) (ho p) (hwin p) (hState p) (hPosition p) (hInt p) (y p)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEnergy p)) hC)
  have proj {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (L : Q →L[ℝ] A) (f : I → Point → A)
      (eq : ∀ p x, L (primalTrace (q p) (F p) x) = f p x)
      (hzero : Bound (fun p => f p (z p))) : SmoothJetBound z k f := by
    have ef (p : I) : f p = L ∘ primalTrace (q p) (F p) :=
      funext (fun x => (eq p x).symm)
    refine ⟨fun p => by rw [ef]; exact L.contDiff.contDiffAt.comp _ (hP p),?_⟩
    intro α ha
    cases α with
    | nil => exact hzero
    | cons i α =>
      have hl : Bound (fun _ : I => L) := ⟨‖L‖,norm_nonneg _,fun _ => le_rfl⟩
      exact (hl.apply (hb (i::α) (by simp) ha)).congr fun p => by
        rw [ef]
        exact (jet_linear (hP p) L (i::α)).symm
  exact ⟨proj Uproj _ (fun p => primal_U (q p) (F p)) hU₀,
    proj Xproj _ (fun p => primal_X (q p) (F p)) hX₀⟩

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_primal_smooth_bounds

