import FriedrichsNativeDensity

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Cusp.Cartesian Cusp.StripNorm Cusp.SimpleWave
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 1300000
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
variable {R : ℝ} (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i)
variable [Fact (0 < period 0)] [Fact (0 < period 1)]

theorem native_slice_envelope (u : Cylinder3 (period 0) (period 1) → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) {C : ℝ} (hC : 0 ≤ C)
    (hI : Integrable (trueSixDensity u)) (hB : (∫ x, trueSixDensity u x) ≤ C) :
    (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u) 2 volume) ∧
    (∑ α ∈ sw, (eLpNorm (cylinderJet ax α u) 2 volume).toReal) ≤ ((sw).card : ℝ) * Real.sqrt C := by
  have hLp := trueSix_memLp u hu hI
  refine ⟨hLp,?_⟩
  let J (α : List (Fin 3)) : L2Cylinder (period 0) (period 1) E :=
    if hα : α.length ≤ 6 then (hLp α hα).toLp (cylinderJet ax α u) else 0
  have hRep (α : List (Fin 3)) (ha : α.length ≤ 6) :
      (⇑(J α) : Cylinder3 (period 0) (period 1) → E) =ᵐ[volume] cylinderJet ax α u := by
    simp only [J,dif_pos ha]
    exact (hLp α ha).coeFn_toLp
  have hs : (∑ α ∈ sw, ‖J α‖^2) ≤ C :=
    (trueSixDensity_of_rep J hRep).2.symm.trans_le hB
  calc
    _ ≤ ∑ _α ∈ sw, Real.sqrt C := by
      apply Finset.sum_le_sum
      intro α hα
      have H : ‖J α‖ ≤ Real.sqrt C := (Real.le_sqrt (norm_nonneg _) hC).mpr
        ((Finset.single_le_sum (fun α _ => sq_nonneg ‖J α‖) hα).trans hs)
      simpa only [J,dif_pos (StripNorm.mem_words.mp hα),Lp.norm_toLp] using H
    _ = _ := by simp [nsmul_eq_mul]

theorem native_input_of_slice_bound
    (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (g : Space 2 → E) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ i, Function.Periodic g ((axes hr period hp).period i))
    (H : Set E) (s C : ℝ) (hC : 0 ≤ C)
    (hB : SliceBound (axes hr period hp) (cylinderVolume hr period hp)
      (f ∘ longitudinal 2) H g s C) :
    ∃ u : Cylinder3 (period 0) (period 1) → E,
      (u ∘ cover3 = fun x => g (nativeJoin s x) - f (x 0)) ∧ ContDiff ℝ ∞ (u ∘ cover3) ∧
      (∀ x, f x.1 + u x ∈ H) ∧
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u) 2 volume) ∧
      (∑ α ∈ sw, (eLpNorm (cylinderJet ax α u) 2 volume).toReal) ≤ ((sw).card : ℝ) * Real.sqrt C := by
  let b := f ∘ longitudinal 2
  have hb : ContDiff ℝ ∞ b := hf.comp (longitudinal 2).contDiff
  let v := fun x : Point 2 => g (nativeJoin s x) - f (x 0)
  have hV (i : Fin 2) : Function.Periodic v (period i • ax i.succ) := by
    intro x
    have hg' := hper i (nativeJoin s x)
    rw [axes_period] at hg'
    dsimp only [v]
    rw [nativeJoin_shift,hg']
    simp [Pi.single_apply,Fin.succ_ne_zero]
  let u : Cylinder3 (period 0) (period 1) → E := descendSlice v
  have hE : u ∘ cover3 = v := descendSlice_cover v (hV 0) (hV 1)
  have hu : ContDiff ℝ ∞ (u ∘ cover3) := by
    rw [hE]
    exact (native_slice_smooth g hg s).sub (hf.comp (contDiff_apply ℝ ℝ 0))
  have he' : u ∘ cover3 = fun x => g (nativeJoin s x) - b (nativeJoin s x) := hE
  obtain ⟨hInt,hEq⟩ := native_density_integral_from_slice hr period hp g b hg hb s u he'
  have hIn : Integrable (trueSixDensity u) := hInt.mp hB.2.1
  have hEn : (∫ x, trueSixDensity u x) ≤ C := hEq.symm.trans_le hB.2.2
  refine ⟨u,hE,hu,?_,native_slice_envelope period u hu hC hIn hEn⟩
  intro x
  obtain ⟨y,rfl⟩ := cover3_surjective x
  have he := congrFun hE y
  change u (cover3 y) = g (nativeJoin s y) - f (y 0) at he
  rw [he]
  change f (y 0) + (g (nativeJoin s y) - f (y 0)) ∈ H
  rw [add_comm,sub_add_cancel]
  obtain ⟨z,Δ,eq,per,_⟩ := (axes hr period hp).cylinder_pair (axes_span hr period hp) hper hper (nativeJoin s y)
  rw [eq,per]
  exact hB.1 z

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.native_input_of_slice_bound
