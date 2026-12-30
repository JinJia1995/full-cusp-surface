import MHDFourCusp.RecoveryEndpointSameColumn

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column

def fineImageCost (ι : Type*) [Fintype ι] (M : ℝ) :=
  M*(1+(Fintype.card ι : ℝ)*M)+2*M

/-- The normalized bounds control the frozen fine map uniformly,
without an inverse spacing or an inverse amplitude. -/
theorem fine_image_cost {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Coeff ι E) (w : E × (ι → E) × (ι → ℝ)) {δ M : ℝ}
    (h : Equivalence.Bounds c δ M) :
    let L : Coupling.Pieces ι E := ⟨w.1,w.2.1,w.2.2⟩
    ‖(Coupling.imageZ c L,Coupling.imageB c L)‖ ≤ fineImageCost ι M * ‖w‖ := by
  classical
  have hM := zero_le_one.trans h.one
  have hb (v : ℝ) (hv : 0 ≤ v) (h₂ : v^2 ≤ M) : v ≤ M := by
    have hd : M ≤ M^2 := by nlinarith only [mul_nonneg hM (sub_nonneg.mpr h.one)]
    exact (sq_le_sq₀ hv hM).mp (h₂.trans hd)
  have hM₁ := hb _ (norm_nonneg _) h.normal
  have hR := hb _ (norm_nonneg _) h.polar
  have hC (i : ι) : ‖c.C i‖ ≤ M := hb _ (norm_nonneg _)
    ((Finset.single_le_sum (f := fun j => ‖c.C j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h.transverse)
  have hcost : 0 ≤ fineImageCost ι M := by unfold fineImageCost; positivity
  have hv : ‖w.1‖ ≤ ‖w‖ := norm_fst_le _
  have hW (i : ι) : ‖w.2.1 i‖ ≤ ‖w‖ :=
    (norm_le_pi_norm w.2.1 i).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  have hK (i : ι) : ‖w.2.2 i‖ ≤ ‖w‖ :=
    (norm_le_pi_norm w.2.2 i).trans ((norm_snd_le w.2).trans (norm_snd_le w))
  have hCi (i : ι) : ‖c.C i (w.2.1 i)‖ ≤ M*‖w‖ :=
    ((c.C i).le_opNorm _).trans (mul_le_mul (hC _) (hW _) (norm_nonneg _) hM)
  let L : Coupling.Pieces ι E := ⟨w.1,w.2.1,w.2.2⟩
  let T := (Coupling.imageZ c L,Coupling.imageB c L)
  have h1 : ‖T.1‖ ≤ fineImageCost ι M * ‖w‖ := by
    change ‖c.M (w.1 + ∑ i, c.C i (w.2.1 i))‖ ≤ _
    have hs : ‖∑ i, c.C i (w.2.1 i)‖ ≤ (Fintype.card ι : ℝ)*(M*‖w‖) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hCi i).trans_eq ?_)
      simp [nsmul_eq_mul]
    calc
      _ ≤ M*(‖w‖+(Fintype.card ι : ℝ)*(M*‖w‖)) := ((c.M).le_opNorm _).trans
        (mul_le_mul hM₁ ((norm_add_le _ _).trans (add_le_add hv hs))
          (norm_nonneg _) hM)
      _ = M*(1+(Fintype.card ι : ℝ)*M)*‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold fineImageCost; linarith) (norm_nonneg _)
  have h2 : ‖T.2‖ ≤ fineImageCost ι M * ‖w‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hcost (norm_nonneg _))).mpr
    intro i
    change ‖c.M (w.2.1 i) - w.2.2 i • c.R‖ ≤ _
    have hw := ((c.M).le_opNorm (w.2.1 i)).trans
      (mul_le_mul hM₁ (hW i) (norm_nonneg _) hM)
    have hk : ‖w.2.2 i • c.R‖ ≤ ‖w‖*M := by
      rw [norm_smul]
      exact mul_le_mul (hK i) hR (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ M*‖w‖ + ‖w‖*M := (norm_sub_le _ _).trans (add_le_add hw hk)
      _ = (2*M)*‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by
          unfold fineImageCost
          exact le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
  exact max_le h1 h2

end MHDFourCusp.MHD.PressureWord.Recovery

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.fine_image_cost
