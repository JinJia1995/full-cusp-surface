import MHDFourCusp.TiltedRowUniform
import MHDFourCusp.TiltedLowerClockScale

/-!
# Uniform controls for a prescribed entrance clock

For g = 1 + ε ψ, each positive clock derivative is O(ε).
The empty word uses the lower lapse and the small tilt. The
first derivative bounds for the lapse and the undivided tilt are
chosen before ε on a compact box.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology Set
open PressureRows (Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

structure RowClockBounds (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (X : Set Point)
    (N : ℕ) (G B Γ : ℝ) : Prop where
  lapse : ∀ {ε x}, 0 ≤ ε → ε ≤ 1 → x ∈ X → |lowerLapse ψ ε x| ≤ G
  derivative : ∀ {ε x}, 0 ≤ ε → ε ≤ 1 → x ∈ X → ∀ i : Index,
    ‖step i (lowerLapse ψ ε) x‖ ≤ B ∧
      ‖step i (lowerClockSlope t (lowerLapse ψ ε)) x‖ ≤ B
  branches : ∀ {ε x}, 0 ≤ ε → ε ≤ 1 → x ∈ X → 1/2 ≤ lowerLapse ψ ε x →
    (∑ i, |lowerClockSlope t (lowerLapse ψ ε) x i|) ≤ 1/4 →
    ∀ (ν : ClockBranch) (β : Word), β.length ≤ N-1 →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (lowerLapse ψ ε y) (lowerClockSlope t (lowerLapse ψ ε) y) ν)) x‖ ≤ Γ

theorem clock_slope_smooth (t : Point →L[ℝ] ℝ) (g : Point → ℝ) {x : Point}
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (lowerClockSlope t g) x :=
  contDiffAt_pi.mpr fun i => t.contDiff.contDiffAt.mul (step_smooth hg (sideIndex i))

/-- Bound every component of the vector slope on the same set of
clock parameters. This includes the zeroth and the first derivative. -/
theorem profile_slope_jets (t : Point →L[ℝ] ℝ) (P : ClockProfiles) (N : ℕ)
    {X : Set Point} (hX : IsCompact X) :
    ∃ A ≥ (0:ℝ), ∀ ψ, P.Mem ψ → ∀ x ∈ X, ∀ β : Word, β.length ≤ N →
      ‖jet β (lowerClockSlope t ψ) x‖ ≤ A := by
  choose A hA ha using fun i : Axis => (P.slope t i).jet_bound N hX
  have hs : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  refine ⟨_,hs,?_⟩
  intro ψ hp x hx β hn
  rw [pi_norm_le_iff_of_nonneg hs]
  intro i
  have hj : jet β (fun y => lowerClockSlope t ψ y i) x = jet β (lowerClockSlope t ψ) x i :=
    jet_linear (clock_slope_smooth t ψ hp.smooth.contDiffAt) (ContinuousLinearMap.proj i) β
  rw [← hj]
  exact (ha i _ (hp.slope t i) x hx β hn).trans
    (Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ i))

theorem row_clock_family (t : Point →L[ℝ] ℝ) (P : ClockProfiles) (N : ℕ)
    {X : Set Point} (hX : IsCompact X) :
    ∃ G B Γ : ℝ, ∀ ψ, P.Mem ψ → RowClockBounds t ψ X N G B Γ := by
  obtain ⟨G,_,hg⟩ := P.jet_bound 1 hX
  obtain ⟨A,_,ha⟩ := profile_slope_jets t P 1 hX
  obtain ⟨C,hC,hc⟩ := entrance_positive_clock_family t P (N-1) hX
  refine ⟨1+G,max G A,max 2 C,?_⟩
  intro ψ hp
  have hψ := hp.smooth
  constructor
  · intro ε x he he₁ hx
    change |1 + ε * ψ x| ≤ 1 + G
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg he]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) he₁).trans
      (by rw [← Real.norm_eq_abs]; exact hg ψ hp x hx [] (by simp)))
  · intro ε x he he₁ hx i
    have hs : lowerClockSlope t (lowerLapse ψ ε) =
        fun y => ε • lowerClockSlope t ψ y := by
      funext y j
      change t y * D (dy j) (lowerLapse ψ ε) y = ε * (t y * D (dy j) ψ y)
      rw [lowerLapse_derivative ψ ε y _ (hψ.differentiable (by simp) y)]
      ring
    have hj : step i (lowerClockSlope t (lowerLapse ψ ε)) x =
        ε • step i (lowerClockSlope t ψ) x := by
      rw [hs]
      exact jet_linear (clock_slope_smooth t ψ hψ.contDiffAt)
        (ε • ContinuousLinearMap.id ℝ (Axis → ℝ)) [i]
    constructor
    · have h : step i (lowerLapse ψ ε) x = ε * step i ψ x :=
        lowerLapse_derivative ψ ε x (Cartesian.e i) (hψ.differentiable (by simp) x)
      rw [h,norm_mul,Real.norm_eq_abs,abs_of_nonneg he]
      exact (mul_le_of_le_one_left (norm_nonneg _) he₁).trans ((hg ψ hp x hx [i] le_rfl).trans (le_max_left _ _))
    · rw [hj,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
      exact (mul_le_of_le_one_left (norm_nonneg _) he₁).trans ((ha ψ hp x hx [i] le_rfl).trans (le_max_right _ _))
  · intro ε x he he₁ hx hmin htilt
    have hm : -(1/2 : ℝ) ≤ ε * ψ x := by unfold lowerLapse at hmin; linarith
    exact row_clock_all (lowerLapse ψ ε) (lowerClockSlope t (lowerLapse ψ ε)) x (N-1)
      he₁ hC hmin htilt (hc ψ hp ε he he₁ x hx hm)

theorem row_clock_bounds (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (N : ℕ)
    {X : Set Point} (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ G B Γ : ℝ, RowClockBounds t ψ X N G B Γ := by
  obtain ⟨G,B,Γ,h⟩ := row_clock_family t (.fixed ψ hψ) N hX
  exact ⟨G,B,Γ,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

theorem invariant_derivative (g : Point → ℝ) (x v : Point)
    (hg : DifferentiableAt ℝ g x) (hi : ∀ s : ℝ, g (x + s • v) = g x) :
    D v g x = 0 := by
  let Y : ℝ → Point := fun s => x + s • v
  have hY : HasDerivAt Y v 0 := by
    simpa only [Y,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h₀ : Y 0 = x := by simp [Y]
  have h : DifferentiableAt ℝ g (Y 0) := by rw [h₀]; exact hg
  have hh := h.hasFDerivAt.comp_hasDerivAt (0:ℝ) hY
  have he : g ∘ Y = fun _ => g x := funext hi
  rw [he,h₀] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem inverse_word_diff (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (z : Point → Q) (ht : t dt = 1)
    (hpos : 0 < g x) (hg : ContDiff ℝ ∞ g)
    (hi : g (clockChange t dt g x) = g x)
    (hz : ContDiffAt ℝ ∞ (z ∘ affineClock t d₀ g) x) :
    DifferentiableAt ℝ (nativeAffineWord t d₀ g α z) (affineClock t d₀ g x) := by
  let p := affineClock t d₀ g x
  let I := fun y => clockChange t dt (fun u => (g u)⁻¹) (y-d₀)
  have hp : p-d₀ = clockChange t dt g x := add_sub_cancel_right _ _
  have hin : g (p-d₀) ≠ 0 := by rw [hp,hi]; exact hpos.ne'
  have hI : I p = x := by
    unfold I
    rw [hp]
    exact PressureRows.clock_inverse_at t dt g x ht hpos.ne' hi
  have hg' : DifferentiableAt ℝ (fun u => (g u)⁻¹) (p-d₀) :=
    (hg.differentiable (by simp) _).inv hin
  have hd : DifferentiableAt ℝ I p :=
    (PressureRows.clockChange_D t dt (fun u => (g u)⁻¹) (p-d₀) dt hg').diff.comp p
      (differentiableAt_id.sub (differentiableAt_const _))
  have hj : DifferentiableAt ℝ (jet α (z ∘ affineClock t d₀ g)) (I p) := by
    rw [hI]
    exact (jet_smooth hz α).differentiableAt (by simp)
  exact hj.comp p hd

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_clock_family
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.row_clock_bounds
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.inverse_word_diff
