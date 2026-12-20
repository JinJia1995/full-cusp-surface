import FriedrichsTruncatedData
import RegEquation

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENat
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem dataBump_iterated_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ n (⇑dataBump) t‖ ≤ M := by
  have hB : HasCompactSupport (⇑dataBump) := dataBump.hasCompactSupport
  have hD : HasCompactSupport (iteratedFDeriv ℝ n (⇑dataBump)) := hB.iteratedFDeriv n
  have hC : Continuous (fun t => ‖iteratedFDeriv ℝ n (⇑dataBump) t‖) :=
    ((contDiff_infty.mp (show ContDiff ℝ ∞ (⇑dataBump) from dataBump.contDiff) n).continuous_iteratedFDeriv (m := n) le_rfl).norm
  obtain ⟨M,hM⟩ := (hD.image hC).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun t => ?_⟩
  by_cases ht : t ∈ tsupport (iteratedFDeriv ℝ n (⇑dataBump))
  · exact (hM ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  · have hz : iteratedFDeriv ℝ n (⇑dataBump) t = 0 := by
      by_contra hh
      exact ht (subset_closure hh)
    rw [hz,norm_zero]
    exact le_max_right _ _

def truncationAxis (R : ℝ) : Point 2 →L[ℝ] ℝ :=
  R⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0

theorem truncationAxis_apply (R : ℝ) (x : Point 2) : truncationAxis R x = x 0 / R := by
  simp [truncationAxis,div_eq_mul_inv,mul_comm]

theorem truncationAxis_slot_bound {R : ℝ} (hR : 1 ≤ R) (j : Fin 3) :
    ‖truncationAxis R (ax j)‖ ≤ 1 := by
  rw [truncationAxis_apply]
  by_cases hj : j = 0
  · subst j
    simpa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ R by linarith)] using
      (div_le_one (show 0 < R by linarith)).mpr hR
  · simp [Pi.single_eq_of_ne (Ne.symm hj)]

theorem cutoff_mixed_uniform (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R → ∀ α : List (Fin 3), α.length ≤ n →
      ∀ x : Point 2, ‖mixed ax α (fun z : Point 2 => dataBump (z 0/R)) x‖ ≤ M := by
  classical
  choose M hM hBound using dataBump_iterated_bound
  refine ⟨∑ k ∈ Finset.range (n+1), M k, Finset.sum_nonneg (fun k _ => hM k), ?_⟩
  intro R hR α hα x
  let L := truncationAxis R
  have he : (fun z : Point 2 => dataBump (z 0/R)) = (⇑dataBump) ∘ L :=
    funext fun z => congrArg dataBump (truncationAxis_apply R z).symm
  rw [he,mixed_slots ax α (dataBump.contDiff.comp L.contDiff),
    L.iteratedFDeriv_comp_right (contDiff_infty.mp (show ContDiff ℝ ∞ (⇑dataBump) from dataBump.contDiff) α.length) x le_rfl]
  change ‖iteratedFDeriv ℝ α.length (⇑dataBump) (L x) (fun i => L (ax (slots α i)))‖ ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ α.length (⇑dataBump) (L x)‖ *
        ∏ i : Fin α.length, ‖L (ax (slots α i))‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ α.length (⇑dataBump) (L x)‖ * 1 :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun _ _ => truncationAxis_slot_bound hR _)) (norm_nonneg _)
    _ ≤ M α.length := by rw [mul_one]; exact hBound _ _
    _ ≤ _ := Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range.mpr (by omega))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cutoff_mixed_uniform

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENat
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_smul_pointwise_bound (α : List (Fin 3)) (x : Point 2) {M N : ℝ}
    (hM : 0 ≤ M) (_hN : 0 ≤ N) {f : Point 2 → ℝ} {u : Point 2 → E}
    (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (hfB : ∀ β : List (Fin 3), β.length ≤ α.length → ‖mixed ax β f x‖ ≤ M)
    (huB : ∀ β : List (Fin 3), β.length ≤ α.length → ‖mixed ax β u x‖ ≤ N) :
    ‖mixed ax α (fun z => f z • u z) x‖ ≤ 2 ^ α.length * (M * N) := by
  induction α generalizing f u with
  | nil =>
    change ‖f x • u x‖ ≤ 2 ^ (0:ℕ) * (M*N)
    simpa only [pow_zero,one_mul,norm_smul] using
      (mul_le_mul (hfB [] (by simp)) (huB [] (by simp)) (norm_nonneg _) hM)
  | cons j α ih =>
    let df := directional ax j f
    let du := directional ax j u
    have hf' : ContDiff ℝ ∞ df := Cusp.Embedding.mixed_smooth ax [j] hf
    have hu' : ContDiff ℝ ∞ du := Cusp.Embedding.mixed_smooth ax [j] hu
    have hh : directional ax j (fun z => f z • u z) =
        (fun z => df z • u z) + (fun z => f z • du z) := by
      funext z
      simp only [directional,Pi.add_apply,df,du]
      rw [((hf.differentiable (by simp) z).hasFDerivAt.smul
        (hu.differentiable (by simp) z).hasFDerivAt).fderiv]
      simp [add_comm]
    rw [mixed_cons,hh,Cusp.Reg.mixed_add_local ax α
      (hf'.smul hu).contDiffAt (hf.smul hu').contDiffAt]
    have h₁ := ih hf' hu (fun β hβ => hfB (j :: β) (by simpa using hβ))
      (fun β hβ => huB β (by simp; omega))
    have h₂ := ih hf hu' (fun β hβ => hfB β (by simp; omega))
      (fun β hβ => huB (j :: β) (by simpa using hβ))
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ 2 ^ α.length * (M*N) + 2 ^ α.length * (M*N) := add_le_add h₁ h₂
      _ = _ := by simp only [List.length_cons,pow_succ]; ring

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.mixed_smul_pointwise_bound
