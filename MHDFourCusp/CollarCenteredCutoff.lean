import MHDFourCusp.CollarNativeDataBudget
import FriedrichsNativeSlice
import FriedrichsTruncationBound

/-! Cut a centered incoming datum using only its germ on a fixed open
slab. Nothing is assumed about its derivatives or periodicity outside
that slab. -/
set_option autoImplicit false
noncomputable section
namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Filter Cusp.Chain
open scoped ContDiff Topology
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
section Local
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_smul_local_bound (α : List (Fin 3)) (x : Point 2) {M N : ℝ}
    (hM : 0 ≤ M) {f : Point 2 → ℝ} {u : Point 2 → E}
    (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x)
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
    have hf' : ContDiffAt ℝ ∞ df x := Cusp.Entry.dir_smooth ax j hf
    have hu' : ContDiffAt ℝ ∞ du x := Cusp.Entry.dir_smooth ax j hu
    have hh : directional ax j (fun z => f z • u z) =ᶠ[𝓝 x]
        (fun z => df z • u z) + (fun z => f z • du z) := by
      filter_upwards [Cusp.Entry.diff_near hf,Cusp.Entry.diff_near hu] with z hfz huz
      simp only [directional,Pi.add_apply,df,du]
      rw [(hfz.hasFDerivAt.smul huz.hasFDerivAt).fderiv]
      simp [add_comm]
    rw [mixed_cons,(Cusp.Germ.mixed_eventuallyEq ax α hh).eq_of_nhds,
      Cusp.Reg.mixed_add_local ax α (hf'.smul hu) (hf.smul hu')]
    have h₁ := ih hf' hu (fun β hβ => hfB (j :: β) (by simpa using hβ))
      (fun β hβ => huB β (by simp; omega))
    have h₂ := ih hf hu' (fun β hβ => hfB β (by simp; omega))
      (fun β hβ => huB (j :: β) (by simpa using hβ))
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ 2 ^ α.length * (M*N) + 2 ^ α.length * (M*N) := add_le_add h₁ h₂
      _ = _ := by simp only [List.length_cons,pow_succ]; ring

def centeredBump (r : ℝ) (x : Point 2) : ℝ := dataBump (x 0/r)

theorem centeredBump_one {r : ℝ} (hr : 0 < r) {x : Point 2} (hx : |x 0| ≤ r) :
    centeredBump r x = 1 := by
  unfold centeredBump
  apply dataBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  exact (div_le_iff₀ hr).2 (by simpa [dataBump] using hx)

theorem centeredBump_zero {r : ℝ} (hr : 0 < r) {x : Point 2} (hx : 2*r ≤ |x 0|) :
    centeredBump r x = 0 := by
  unfold centeredBump
  apply dataBump.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  exact (le_div_iff₀ hr).2 (by simpa [dataBump] using hx)

theorem centeredBump_smooth (r : ℝ) : ContDiff ℝ ∞ (centeredBump r) :=
  dataBump.contDiff.comp ((contDiff_apply ℝ ℝ 0).div_const r)

theorem centeredBump_jets (r : ℝ) (n : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ α : List (Fin 3), α.length ≤ n → ∀ x,
      ‖mixed ax α (centeredBump r) x‖ ≤ M := by
  classical
  choose M hM hBound using dataBump_iterated_bound
  let L := truncationAxis r
  let B := max 1 ‖L‖
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨(∑ k ∈ Finset.range (n+1), M k)*B^n, mul_nonneg (Finset.sum_nonneg fun k _ => hM k)
    (pow_nonneg (zero_le_one.trans hB) _), ?_⟩
  intro α hα x
  have he : centeredBump r = (⇑dataBump) ∘ L :=
    funext fun z => congrArg dataBump (truncationAxis_apply r z).symm
  rw [he,mixed_slots ax α (dataBump.contDiff.comp L.contDiff),
    L.iteratedFDeriv_comp_right (contDiff_infty.mp
      (show ContDiff ℝ ∞ (⇑dataBump) from dataBump.contDiff) α.length) x le_rfl]
  change ‖iteratedFDeriv ℝ α.length (⇑dataBump) (L x) (fun i => L (ax (slots α i)))‖ ≤ _
  have hslot (j : Fin 3) : ‖L (ax j)‖ ≤ B := by
    refine (L.le_opNorm _).trans ?_
    have hnorm : ‖ax j‖ = 1 := by
      rw [Pi.norm_single]; norm_num
    rw [hnorm,mul_one]
    exact le_max_right _ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ α.length (⇑dataBump) (L x)‖ *
        ∏ i : Fin α.length, ‖L (ax (slots α i))‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ M α.length * B^α.length := by
      apply mul_le_mul (hBound _ _) _ (by positivity) (hM _)
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (L (ax (slots α i)))) (fun i _ => hslot _)
    _ ≤ _ := mul_le_mul
      (Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range.mpr (by omega)))
      (pow_le_pow_right₀ hB hα) (pow_nonneg (zero_le_one.trans hB) _) (Finset.sum_nonneg fun k _ => hM k)

def centeredCut (r : ℝ) (u : Point 2 → E) (x : Point 2) := centeredBump r x • u x

theorem centeredCut_zero_germ {r : ℝ} (hr : 0 < r) (u : Point 2 → E)
    {x : Point 2} (hx : 2*r < |x 0|) : centeredCut r u =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous (fun z : Point 2 => |z 0|) := (continuous_apply 0).abs
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hx] with z hz
  simp [centeredCut,centeredBump_zero hr hz.le]

theorem centeredCut_smooth {r : ℝ} (hr : 0 < r) (u : Point 2 → E)
    (hu : ∀ x : Point 2, |x 0| ≤ 2*r → ContDiffAt ℝ ∞ u x) :
    ContDiff ℝ ∞ (centeredCut r u) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : |x 0| ≤ 2*r
  · exact (centeredBump_smooth r).contDiffAt.smul (hu x hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (centeredCut_zero_germ hr u (lt_of_not_ge hx))

theorem centeredCut_jets {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ (u : Point 2 → E) (A : ℝ), 0 ≤ A →
      (∀ x : Point 2, |x 0| ≤ 2*r → ContDiffAt ℝ ∞ u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ n → ‖mixed ax β u x‖ ≤ A) →
      ∀ x β, β.length ≤ n → ‖mixed ax β (centeredCut r u) x‖ ≤ B*A := by
  obtain ⟨M,hM,h⟩ := centeredBump_jets r n
  refine ⟨2^n*M,by positivity,?_⟩
  intro u A hA hu hj x β hβ
  by_cases hx : |x 0| ≤ 2*r
  · refine (mixed_smul_local_bound β x hM (centeredBump_smooth r).contDiffAt (hu x hx)
      (fun γ hγ => h γ (hγ.trans hβ) x) (fun γ hγ => hj x hx γ (hγ.trans hβ))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hβ)
      (mul_nonneg hM hA)
  · rw [(Cusp.Germ.mixed_eventuallyEq ax β (centeredCut_zero_germ hr u (lt_of_not_ge hx))).eq_of_nhds]
    change ‖mixed ax β (0 : Point 2 → E) x‖ ≤ _
    rw [Reg.mixed_zero]
    simp only [Pi.zero_apply,norm_zero]
    positivity

theorem centeredCut_periodic {r : ℝ} (hr : 0 < r) (u : Point 2 → E) (p : ℝ) (j : Fin 3)
    (hj : j ≠ 0)
    (h : ∀ x : Point 2, |x 0| ≤ 2*r → u (x + p • ax j) = u x) :
    Function.Periodic (centeredCut r u) (p • ax j) := by
  intro x
  have he : (x + p • ax j) 0 = x 0 := by
    simp [Pi.single_apply,hj,Ne.symm hj]
  by_cases hx : |x 0| ≤ 2*r
  · simp only [centeredCut,centeredBump,he,h x hx]
  · have hzero (y : Point 2) (hy : y 0 = x 0) : centeredBump r y = 0 := by
      exact centeredBump_zero hr (by rw [hy]; exact (lt_of_not_ge hx).le)
    simp only [centeredCut,hzero _ he,hzero _ rfl,zero_smul]


end Local

section Cylinder
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]

theorem centeredCut_cylinder {r : ℝ} (hr : 0 < r) (n : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ M ≥ (0:ℝ), ∀ u : Point 2 → E,
      (∀ x : Point 2, |x 0| ≤ 2*r → ContDiffAt ℝ ∞ u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ n → ‖mixed ax β u x‖ ≤ A) →
      (∀ x : Point 2, |x 0| ≤ 2*r → u (x+p • ax 1) = u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → u (x+q • ax 2) = u x) →
      ∃ U : Cylinder3 p q → E,
        U ∘ cover3 = centeredCut r u ∧
        ContDiff ℝ ∞ (U ∘ cover3) ∧
        (∀ x : Point 2, |x 0| ≤ r → U (cover3 x) = u x) ∧
        (∃ S ≥ (1:ℝ), cylinderTruncate S U = U) ∧
        (∀ β, β.length ≤ n → MemLp (cylinderJet ax β U) 2 volume) ∧
        (∑ β ∈ StripNorm.words (Fin 3) n, (eLpNorm (cylinderJet ax β U) 2 volume).toReal) ≤ M := by
  obtain ⟨B,hB,hjet⟩ := centeredCut_jets (E := E) hr n
  obtain ⟨M,hM,hbudget⟩ := uniform_compact_jet_budget (p := p) (q := q) (E := E)
    (2*r) (B*A) (mul_nonneg hB hA) n
  refine ⟨M,hM,?_⟩
  intro u hs hj hp hq
  let U := descendSlice (p := p) (q := q) (centeredCut r u)
  have he : U ∘ cover3 = centeredCut r u := descendSlice_cover _ 
    (centeredCut_periodic hr u p 1 (by decide) hp)
    (centeredCut_periodic hr u q 2 (by decide) hq)
  have hU : ContDiff ℝ ∞ (U ∘ cover3) := he.symm ▸ centeredCut_smooth hr u hs
  have hzero (x : Cylinder3 p q) (hx : 2*r < |x.1|) : U x = 0 := by
    have he' := congrFun he (cylinderSection x)
    change U (cover3 (cylinderSection x)) = centeredCut r u (cylinderSection x) at he'
    rw [cover3_cylinderSection] at he'
    exact he'.trans (by simp [centeredCut,centeredBump_zero hr (x := cylinderSection x) hx.le])
  refine ⟨U,he,hU,?_,compact_cylinder_truncation U (2*r) hzero,?_⟩
  · intro x hx
    exact (congrFun he x).trans (by simp [centeredCut,centeredBump_one hr hx])
  · apply hbudget U hU hzero
    intro β hβ x
    unfold cylinderJet
    rw [he]
    exact hjet u A hA hs hj _ _ hβ

end Cylinder

end Cusp.LocalConstruction
end

#print axioms Cusp.LocalConstruction.centeredCut_jets

#print axioms Cusp.LocalConstruction.centeredCut_cylinder
