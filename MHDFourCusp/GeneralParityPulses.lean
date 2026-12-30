import MHDFourCusp.GeneralCompact

/-!
# A compact family of pulses on the full magnetic interval
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Set Filter Topology
open scoped ContDiff

/-- Each mode can use either extremum of the bump derivative. -/
structure Signs where
  value : Family → ℝ
  unit : ∀ i, value i = 1 ∨ value i = -1

def same : Signs := ⟨fun _ => 1, fun _ => Or.inl rfl⟩

def even : Signs := ⟨Family.sign, Family.sign_cases⟩

variable (σ : Signs)

def direction (b : ↥fields) : State :=
  PlaneBlock.synth (background b) (fun i => σ.value i * (genuine i (background b))⁻¹)

def pulse (b : ↥fields) (x : ℝ) : State := Bump.ψ x • direction σ b

theorem supported (b : ↥fields) (x : ℝ) (hx : 1 < |x|) : pulse σ b x = 0 := by
  rw [pulse, Bump.outside hx.le, zero_smul]

theorem plane (b : ↥fields) : PlaneProfile (pulse σ b) := by
  refine ⟨Bump.smooth.smul contDiff_const, ?_, fun x => ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (K := Icc (-1 : ℝ) 1)
    intro x hx
    rw [mem_Icc, ← abs_le]
    exact le_of_not_gt fun h => hx (supported σ b x h)
  · have hd : direction σ b ∈ PlaneBlock.tangent :=
      PlaneBlock.synth_mem (background_mag2 b) _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (PlaneBlock.mem_tangent _).mp
      (PlaneBlock.tangent.smul_mem (Bump.ψ x) hd)
    exact ⟨h₁,h₄,h₃,h₂⟩

theorem continuous_direction : Continuous (direction σ) := by
  unfold direction
  simp only [PlaneBlock.synth_apply]
  apply continuous_finset_sum
  intro i _
  refine Continuous.smul (continuous_const.mul ((genuine_continuous (fun b : ↥fields => b.property)
    continuous_subtype_val i).inv₀ (fun b => genuine_ne i (background_oblique b.property)))) ?_
  rw [continuous_iff_continuousAt]
  intro b
  exact (column_smooth i (background_oblique b.property)).continuousAt.comp
    (f := background ∘ (Subtype.val : ↥fields → ℝ))
    (background_smooth.continuous.comp continuous_subtype_val).continuousAt

theorem derivatives (b : ↥fields) (n : ℕ) :
    iteratedDeriv n (pulse σ b) = fun x => iteratedDeriv n Bump.ψ x • direction σ b := by
  induction n with
  | zero => rw [iteratedDeriv_zero, iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have h := (contDiff_infty.mp Bump.smooth (n+1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
    exact ((h x).hasDerivAt.smul_const _).deriv

theorem jets (n : ℕ) : Continuous (jet (plane σ) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : ↥fields × ℝ => iteratedDeriv n (pulse σ z.1) z.2
  simp_rw [derivatives]
  exact (((contDiff_infty.mp Bump.smooth n).continuous_iteratedDeriv n le_rfl).comp
    continuous_snd).smul ((continuous_direction σ).comp continuous_fst)

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.supported
#print axioms MHDFourCusp.MHD.General.EqualRates.plane
#print axioms MHDFourCusp.MHD.General.EqualRates.continuous_direction
#print axioms MHDFourCusp.MHD.General.EqualRates.derivatives
#print axioms MHDFourCusp.MHD.General.EqualRates.jets
