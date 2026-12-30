import MHDFourCusp.GeneralEntranceWords
import MHDFourCusp.TiltedChartJetBound
import MHDFourCusp.TiltedCollarInverse

/-!
# Uniform derivative estimates for longitudinal inverse maps
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PressureRows (db)
open PressureWord.Top.Joint.Fiber (iterated_norm_of_cartesian_words)
open PressureWord.Top.Joint.Fiber.CollarInverse (weighted first_bound price price_lower)
open Cusp.Chain (slots unpack_slots)
variable {S : Type} {Γ : S → Point → Point} {x : S → Point} {N : ℕ}

theorem word_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {p : Point} (h : ContDiffAt ℝ ∞ f p) (α : Word) :
    ‖PressureWord.jet α f p‖ ≤ ‖iteratedFDeriv ℝ α.length f p‖ := by
  have eq := PressureWord.Products.unpacked (slots α) h
  rw [unpack_slots] at eq
  rw [eq]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have he (i : Index) : ‖Cartesian.e i‖ = 1 :=
    (Pi.norm_single (G := fun _ : Cartesian.Index 2 => ℝ) (i := i) 1).trans norm_one
  simp only [Function.comp_apply,he,Finset.prod_const_one,mul_one,le_refl]

theorem multilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : S → Point → E} (h : SmoothJetBound x N v) :
    ∃ C ≥ (0:ℝ), ∀ s, ∀ m ≤ N, ‖iteratedFDeriv ℝ m (v s) (x s)‖ ≤ C := by
  obtain ⟨A,hA,words⟩ := h.all_words
  refine ⟨4^N*A,by positivity,fun s m hm => ?_⟩
  exact (iterated_norm_of_cartesian_words hA (h.1 s) m
    (fun α hα => words _ (hα.trans_le hm) s)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hA)

/-- A change of the longitudinal coordinate requires no bound on
the value of the inverse. The lower bound is only used at the sample. -/
theorem inverse_positive {f : S → Point → ℝ} {L : Point →L[ℝ] ℝ} {D : ℝ}
    (hN : 1 ≤ N) (hD : 0 < D)
    (hf : SmoothJetBound (fun s => Γ s (x s)) N f)
    (hg : ∀ s, ContDiffAt ℝ ∞ (Γ s) (x s))
    (axis : ∀ s, ∀ᶠ y in 𝓝 (x s), ∃ t : ℝ, Γ s y = y + t • db)
    (level : ∀ s, f s ∘ Γ s =ᶠ[𝓝 (x s)] L)
    (den : ∀ s, 1/D ≤ fderiv ℝ (f s) (Γ s (x s)) db) :
    PositiveJetBound x N Γ := by
  obtain ⟨A,hA,outer⟩ := multilinear hf
  let B := max D (1+D*(A+‖L‖))
  have hv : ‖db‖ ≤ 1 := by simp [db,Divergence.dx,Cartesian.e,Pi.norm_single]
  refine ⟨hg,fun α hp hm => ?_⟩
  refine ⟨price A B N,zero_le_one.trans ((le_max_left _ _).trans (price_lower _ _ _)),?_⟩
  intro s
  let p := fderiv ℝ (f s) (Γ s (x s)) db
  have hd : 0 < p := (one_div_pos.mpr hD).trans_le (den s)
  have hi : 1 ≤ D*p := by rw [mul_comm]; exact (div_le_iff₀ hD).mp (den s)
  have paid : p⁻¹ ≤ D := by rw [← one_div,div_le_iff₀ hd]; exact hi
  have a : ‖fderiv ℝ (f s) (Γ s (x s))‖ ≤ A := by
    have h := outer s 1 hN
    rwa [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] at h
  have first : (1:ℝ)*‖fderiv ℝ (Γ s) (x s)‖ ≤ B := by
    rw [one_mul]
    exact (first_bound (hf.1 s) (hg s) hv hd (axis s) (level s)).trans
      ((add_le_add le_rfl (mul_le_mul paid (add_le_add a le_rfl)
        (by positivity) hD.le)).trans (le_max_right _ _))
  have res := weighted (N := N) zero_lt_one zero_lt_one hA (hf.1 s) (hg s) hv hd
    (hi.trans (mul_le_mul_of_nonneg_right (le_max_left D _) hd.le)) (axis s) (level s)
    first (fun l _ hl => by simpa only [one_pow,one_mul,mul_one] using outer s l hl)
    α.length hp hm
  refine (word_norm (hg s) α).trans ?_
  simpa only [one_pow,one_mul] using res

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.word_norm
#print axioms MHDFourCusp.MHD.General.Entry.multilinear
#print axioms MHDFourCusp.MHD.General.Entry.inverse_positive
