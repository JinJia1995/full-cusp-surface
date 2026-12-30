import MHDFourCusp.GeneralEntranceWords

/-!
# Uniform bounds for the pressure changes of coordinates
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
variable {S E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : S → Point} {N k : ℕ} {r : S → ℝ} {f : S → Point → E}

theorem shorter (h : SmoothJetBound p N f) (hk : k ≤ N) :
    SmoothJetBound p k f :=
  ⟨h.1,fun _ hi => h.2 _ (hi.trans hk)⟩

omit [NormedSpace ℝ E] in
theorem in_compact {K : Set E} (hK : IsCompact K) {v : S → E} (hv : ∀ s, v s ∈ K) :
    Bound v := by
  obtain ⟨C,lim⟩ := hK.isBounded.exists_norm_le
  exact ⟨max C 0,le_max_right _ _,fun s => (lim _ (hv s)).trans (le_max_left _ _)⟩

theorem constant {v : S → E} {B : ℝ} (h : ∀ s, ‖v s‖ ≤ B) :
    SmoothJetBound p N (fun s _ => v s) :=
  SmoothJetBound.const_family ⟨max B 0,le_max_right _ _,fun s => (h s).trans (le_max_left _ _)⟩

theorem all_bits {g : S → Point → State}
    (h : ∀ l : Slot, SmoothJetBound p N (fun s y => g s y l)) :
    SmoothJetBound p N g :=
  (SmoothJetBound.pi h).linear
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.toContinuousLinearMap

theorem const_step {s : ℝ} {g : Point → E} {x : Point} (h : ContDiffAt ℝ ∞ g x)
    (j : Index) :
    step j (fun y => s • g y) x = s • step j g x :=
  jet_linear h (s • ContinuousLinearMap.id ℝ E) [j]

theorem diff_scaled (h : SmoothJetBound p (N+1) (fun s y => r s • f s y))
    (hs : ∀ s, ∀ᶠ x in 𝓝 (p s), ContDiffAt ℝ ∞ (f s) x) (j : Index) :
    SmoothJetBound p N (fun s y => r s • step j (f s) y) := by
  apply (h.diff j).germ
  intro s
  exact (hs s).mono fun x hx => (const_step hx j).symm

theorem unsplit (h : ∀ s, ContDiffAt ℝ ∞ (f s) (p s))
    (hv : Bound (fun s => f s (p s)))
    (hd : ∀ j : Index, SmoothJetBound p N (fun s => step j (f s))) :
    SmoothJetBound p (N+1) f := by
  refine ⟨h,?_⟩
  rintro (_|⟨j,α⟩) ha
  · exact hv
  · exact ((hd j).2 α (by simpa using ha)).congr
      fun s => (congrFun (jet_cons j α (f s)) (p s)).symm

theorem positive {g : S → Point → Point} (h : ∀ s, ContDiffAt ℝ ∞ (g s) (p s))
    (hd : ∀ j : Index, SmoothJetBound p N (fun s => step j (g s))) :
    PositiveJetBound p (N+1) g := by
  refine ⟨h,?_⟩
  rintro (_|⟨j,α⟩) hm ha
  · simp at hm
  · exact ((hd j).2 α (by simpa using ha)).congr
      fun s => (congrFun (jet_cons j α (g s)) (p s)).symm

theorem lower_power (hr : ∀ s, 0 < r s) (hu : ∀ s, r s ≤ 1) {a b : ℕ} (hab : a ≤ b)
    (h : SmoothJetBound p N (fun s y => (r s^b)⁻¹ • f s y)) :
    SmoothJetBound p N (fun s y => (r s^a)⁻¹ • f s y) := by
  have pow : SmoothJetBound p N (fun s _ => r s^(b-a)) :=
    constant (B := 1) (fun s => by rw [Real.norm_eq_abs,abs_of_pos (pow_pos (hr s) _)]
                                   exact pow_le_one₀ (hr s).le (hu s))
  apply (pow.smul h).germ
  intro s
  filter_upwards with y
  rw [smul_smul,show r s^(b-a)*(r s^b)⁻¹ = (r s^a)⁻¹ by
    rw [pow_sub₀ _ (hr s).ne' hab]; have := hr s; field_simp; ring]

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.shorter
#print axioms MHDFourCusp.MHD.General.Entry.in_compact
#print axioms MHDFourCusp.MHD.General.Entry.constant
#print axioms MHDFourCusp.MHD.General.Entry.all_bits
#print axioms MHDFourCusp.MHD.General.Entry.const_step
#print axioms MHDFourCusp.MHD.General.Entry.diff_scaled
#print axioms MHDFourCusp.MHD.General.Entry.unsplit
#print axioms MHDFourCusp.MHD.General.Entry.positive
#print axioms MHDFourCusp.MHD.General.Entry.lower_power
