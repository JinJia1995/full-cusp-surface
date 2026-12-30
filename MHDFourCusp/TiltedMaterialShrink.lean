import RayEmbedding

/-!
# A uniform Sobolev inequality for shrinking three-dimensional cuts

Only the two endpoints of a Taylor segment are viewed in the fixed parent.
The averages, the minimum and all the integrals are taken on the child.
In particular there is no extension of an energy bound to the parent.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section
namespace MHDFourCusp.MaterialShrink
open Cusp Cusp.Cell Cusp.Chain Cusp.Exchange Set MeasureTheory
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Fintype κ] [DecidableEq κ]

/-- The only varying factor on the left is the square root of the
volume. The same constant works on every nondegenerate subrectangle,
including points of its boundary, and for every affine translation. -/
theorem cell_embedding (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : Strip.Point 2), Icc a b ⊆ Icc A B →
      (∀ i, a i < b i) → ∀ (v : D) (f : D → F), ContDiff ℝ ∞ f → ∀ x : Icc a b,
      Real.sqrt ((cellVolume a b).real univ) * ‖f (v + L x.val)‖ ≤
        C * ∑ α ∈ spatialWords t 2, size (cellVolume a b) 1
          (fun y : Icc a b => mixed e α f (v + L y.val)) := by
  obtain ⟨C,hC,jet⟩ := ray_jet (a := A) (b := B) (F := F) L e t p hspace hL 2
  refine ⟨4*C,by positivity,?_⟩
  intro a b hsub hab v f hf x
  let μ := cellVolume a b
  let R := Real.sqrt (μ.real univ)
  let S := spatialWords t 2
  let u := fun (α : List κ) (z : Strip.Point 2) => mixed e α f (v + L z)
  let Q := ∑ α ∈ S, size μ 1 (fun y : Icc a b => u α y.val)
  let T := fun (s : ℝ) (y : Icc a b) => (1-s) • x.val + s • y.val
  let H := fun (s : ℝ) (y : Icc a b) => C * ∑ α ∈ S, ‖u α (T s y)‖
  have hμ : 0 < μ.real univ := cell_mass_pos hab
  have hR : 0 < R := Real.sqrt_pos.mpr hμ
  have hM : size μ 1 (fun _ => (1:ℝ)) = R := by
    simp [size, R, integral_const, smul_eq_mul]
  have hU (α : List κ) : Continuous (u α) :=
    (Composition.smooth e α hf).continuous.comp (continuous_const.add L.continuous)
  have hT : Continuous (Function.uncurry T) :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hH : Continuous (Function.uncurry H) :=
    continuous_const.mul (continuous_finset_sum S (fun α _ => ((hU α).comp hT).norm))
  have bound (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      s^(2*1+1) * (∫ y, H (s^2) y ∂μ) ≤ C * (R * Q) := by
    have he := ray_sum S x u hU (k := 2*1+1) le_rfl hs
    rw [← hM]
    unfold H
    rw [integral_const_mul, mul_left_comm _ C]
    exact mul_le_mul_of_nonneg_left he hC
  have est := ray_finish (k := 1) hab (f (v + L x.val)) H hH bound
    (fun y => jet v f hf ⟨x.val,hsub x.property⟩ ⟨y.val,hsub y.property⟩)
  have hsq : R^2 = μ.real univ := Real.sq_sqrt hμ.le
  change R * ‖f (v + L x.val)‖ ≤ 4*C*Q
  apply le_of_mul_le_mul_left _ hR
  rw [← mul_assoc, ← pow_two, hsq, mul_comm (μ.real univ)]
  exact ((le_div_iff₀ hμ).mp est).trans_eq (by ring)

/-- Apply the estimate with the constant floor of a positive coefficient.
The weight itself need not have any regularity and is never differentiated. -/
theorem weighted_sobolev (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : Strip.Point 2), Icc a b ⊆ Icc A B →
      (∀ i, a i < b i) → ∀ (v : D) (f : D → F) (m E : ℝ) (J : Icc a b → ℝ),
      ContDiff ℝ ∞ f → 0 ≤ m → (∀ y, m ≤ J y) →
      (∀ α : List κ, α.length ≤ 2 → t ∉ α →
        Integrable (fun y : Icc a b => J y * ‖mixed e α f (v + L y.val)‖^2) (cellVolume a b) ∧
        (∫ y : Icc a b, J y * ‖mixed e α f (v + L y.val)‖^2 ∂cellVolume a b) ≤ E) →
      ∀ x : Icc a b, Real.sqrt ((cellVolume a b).real univ) *
        (Real.sqrt m * ‖f (v + L x.val)‖) ≤ C * Real.sqrt E := by
  obtain ⟨C,hC,hemb⟩ := cell_embedding (F := F) A B L e t p hspace hL
  let S := spatialWords t 2
  refine ⟨C*S.card,by positivity,?_⟩
  intro a b hsub hab v f m E J hf hm hJ hmass x
  let μ := cellVolume a b
  let g := fun (α : List κ) (y : Icc a b) => mixed e α f (v + L y.val)
  have term (α : List κ) (hα : α ∈ S) :
      Real.sqrt m * size μ 1 (g α) ≤ Real.sqrt E := by
    obtain ⟨hlen,hnot⟩ := mem_spatialWords.mp hα
    obtain ⟨hI,hbound⟩ := hmass α hlen hnot
    have hc : Continuous (g α) := (Composition.smooth e α hf).continuous.comp
      (continuous_const.add (L.continuous.comp continuous_subtype_val))
    have hi : Integrable (fun y => ‖g α y‖^2) μ :=
      (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcmp := integral_mono (hi.const_mul m) hI
      (fun y => mul_le_mul_of_nonneg_right (hJ y) (sq_nonneg _))
    simp only [size, Pi.one_apply, one_mul]
    rw [← Real.sqrt_mul hm, ← integral_const_mul]
    exact Real.sqrt_le_sqrt (hcmp.trans hbound)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hemb a b hsub hab v f hf x) (Real.sqrt_nonneg _)).trans ?_
  change Real.sqrt m * (C * ∑ α ∈ S, size μ 1 (g α)) ≤ _
  rw [mul_left_comm, Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum term).trans_eq (by simp)) hC

/-- In fixed transverse periods only the square root of the first side
is lost. This formula also tolerates degenerate sides. -/
theorem cell_mass (a b : Strip.Point 2) (hab : a ≤ b) :
    (cellVolume a b).real univ = (b 0 - a 0) * ((b 1 - a 1) * (b 2 - a 2)) := by
  rw [measureReal_def, cellVolume, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Icc_pi_toReal hab, Fin.prod_univ_three]
  ring

theorem sqrt_mass_lower {a b : Strip.Point 2} {ε Δ P : ℝ} (hab : a ≤ b)
    (he : 0 ≤ ε) (hd : 0 ≤ Δ) (hp : 0 ≤ P) (hw : Δ * ε^2 ≤ b 0 - a 0)
    (ht : P ≤ (b 1 - a 1) * (b 2 - a 2)) :
    Real.sqrt (Δ * P) * ε ≤ Real.sqrt ((cellVolume a b).real univ) := by
  rw [cell_mass a b hab, ← Real.sqrt_sq he, ← Real.sqrt_mul (mul_nonneg hd hp)]
  exact Real.sqrt_le_sqrt ((mul_right_comm Δ P (ε^2)).le.trans
    (mul_le_mul hw ht hp (sub_nonneg.mpr (hab 0))))

end MHDFourCusp.MaterialShrink
end

#print axioms MHDFourCusp.MaterialShrink.weighted_sobolev
#print axioms MHDFourCusp.MaterialShrink.sqrt_mass_lower
