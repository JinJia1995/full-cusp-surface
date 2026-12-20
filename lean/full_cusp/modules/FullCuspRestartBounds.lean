import SlabUniform
import SlabJets

/-! Uniform second spacetime derivatives from the spatial slice estimate.
For each spatial unit vector w, differentiate the recovered differential
along w. This controls the whole column D²U(w, ·). Symmetry now controls
D²U(·, w) and gives all directions of the spatial jet, including time. -/
namespace Cusp.FullRestart
open Set Filter Chain Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {Q : E → LocalEnergy.Form E} {Ω H : Set E}

private theorem differential_smooth (sys : Branch.Symmetric A D Q Ω)
    (z : E × (Fin 3 → E)) (hz : z.1 ∈ Ω) :
    ContDiffAt ℝ ∞ (slabDifferential A D) z := by
  have coord (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : E × (Fin 3 → E) => p.2 j) z :=
    (ContinuousLinearMap.proj j : (Fin 3 → E) →L[ℝ] E).contDiff.contDiffAt.comp z contDiffAt_snd
  have col (j : Index 2) : ContDiffAt ℝ ∞ (fun p => slabColumn A D p j) z := by
    cases j with
    | some i => exact coord i
    | none =>
      exact (((sys.longitudinal z.1 hz).comp z contDiffAt_fst |>.clm_apply (coord 0)).add
        (ContDiffAt.sum fun i _ =>
          ((sys.transverse i z.1 hz).comp z contDiffAt_fst).clm_apply (coord i.succ))).neg
  unfold slabDifferential
  apply ContDiffAt.sum
  intro j _
  exact ((ContinuousLinearMap.smulRightL ℝ (Space 2) E)
    (ContinuousLinearMap.proj j)).contDiff.contDiffAt.comp z (col j)

private def dataJet (u : Space 2 → E) (x : Space 2) : E × (Fin 3 → E) :=
  (u x,fun i => directional e (some i) u x)

private theorem dataJet_deriv {u : Space 2 → E} (hu : ContDiff ℝ ∞ u) (x : Space 2) :
    HasFDerivAt (dataJet u) ((fderiv ℝ u x).prod (ContinuousLinearMap.pi
      (fun i : Fin 3 => fderiv ℝ (directional e (some i) u) x))) x := by
  apply ((contDiff_infty_iff_fderiv.mp hu).1 x).hasFDerivAt.prodMk
  apply hasFDerivAt_pi.mpr
  intro i
  exact ((contDiff_infty_iff_fderiv.mp (Composition.smooth e [some i] hu)).1 x).hasFDerivAt

private theorem spatial_symm {u : Space 2 → E} (hu : ContDiff ℝ ∞ u)
    (x v : Space 2) (i : Fin 3) :
    fderiv ℝ (directional e (some i) u) x v =
      fderiv ℝ (fderiv ℝ u) x (e (some i)) v := by
  have h := ((contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hu).2).1 x).hasFDerivAt
  have hv := (ContinuousLinearMap.apply ℝ E (e (some i))).hasFDerivAt.comp x h
  have sym := (contDiff_infty.mp hu 2).contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ E (e (some i))) ∘ fderiv ℝ u) x v = _
  rw [hv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact sym v (e (some i))

set_option maxHeartbeats 700000 in
theorem full_bounds [FiniteDimensional ℝ E] (sys : Branch.Symmetric A D Q Ω)
    (hH : IsCompact H) (sub : H ⊆ Ω) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ u : Space 2 → E, ContDiff ℝ ∞ u → ∀ x, u x ∈ H →
      (∀ᶠ y in 𝓝 x, equation A D u y) →
      (∀ α : List (Index 2), α.length ≤ 2 → none ∉ α → ‖mixed e α u x‖ ≤ B) →
      ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C := by
  let K := H ×ˢ Metric.closedBall (0 : Fin 3 → E) B
  let F := slabDifferential A D
  have hK : IsCompact K := hH.prod (isCompact_closedBall _ _)
  have hc (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ F z := differential_smooth sys z (sub hz.1)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (f := F)
    (fun z hz => (hc z hz).continuousAt.continuousWithinAt)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ F)
    (fun z hz => ((hc z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨max L (M * max L (M*B)),?_⟩
  intro u hu x hx eq b
  have b₁ (i : Fin 3) : ‖directional e (some i) u x‖ ≤ B := b [some i] (by simp) (by simp)
  have hit : dataJet u x ∈ K := by
    refine ⟨hx,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hB).mpr b₁
  have hf := hL _ hit
  have hm := hM _ hit
  have ef : fderiv ℝ u =ᶠ[𝓝 x] F ∘ dataJet u :=
    eq.mono fun _ h => (slabDifferential_eq h).symm
  change ‖(F ∘ dataJet u) x‖ ≤ L at hf
  rw [← ef.eq_of_nhds] at hf
  refine ⟨hf.trans (le_max_left _ _),le_trans ?_ (le_max_right _ _)⟩
  have d := dataJet_deriv hu x
  have chain : fderiv ℝ (fderiv ℝ u) x = (fderiv ℝ F (dataJet u x)).comp
      (fderiv ℝ (dataJet u) x) := by
    rw [ef.fderiv_eq, fderiv_comp x ((hc _ hit).differentiableAt (by simp)) d.differentiableAt]
  have spatial (i : Fin 3) : ‖fderiv ℝ (dataJet u) x (e (some i))‖ ≤ B := by
    rw [d.fderiv,ContinuousLinearMap.prod_apply,Prod.norm_def]
    refine max_le (b₁ i) ((pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_)
    exact b [some j,some i] (by simp) (by simp)
  have mixed_col (i : Fin 3) : ‖fderiv ℝ (fderiv ℝ u) x (e (some i))‖ ≤ M * B := by
    rw [chain,ContinuousLinearMap.comp_apply]
    exact ((fderiv ℝ F _).le_opNorm _).trans (mul_le_mul hm (spatial i)
      (norm_nonneg _) ((norm_nonneg _).trans hm))
  have joint : ‖fderiv ℝ (dataJet u) x‖ ≤ max L (M * B) := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hf.trans (le_max_left _ _)))
    intro v
    rw [d.fderiv,ContinuousLinearMap.prod_apply,Prod.norm_def]
    have hmax := (norm_nonneg _).trans (hf.trans (le_max_left L (M*B)))
    refine max_le (((fderiv ℝ u x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hf.trans (le_max_left _ _)) (norm_nonneg _)))
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hmax (norm_nonneg v))).mpr fun i => ?_)
    change ‖fderiv ℝ (directional e (some i) u) x v‖ ≤ _
    rw [spatial_symm hu x v i]
    exact ((fderiv ℝ (fderiv ℝ u) x (e (some i))).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((mixed_col i).trans (le_max_right _ _)) (norm_nonneg _))
  rw [chain]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hm joint (norm_nonneg _) ((norm_nonneg _).trans hm))


/-- The reference curve need not itself be a profile. On a fixed bounded
longitudinal interval its smoothness supplies the reference contribution
to the Sobolev inequality. -/
theorem spatial_bounds [FiniteDimensional ℝ E] {R : ℝ} (hr : 0 < R)
    (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i) {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : Space 2 → E, ContDiff ℝ ∞ U →
      (∀ i, Function.Periodic U ((axes hr period hp).period i)) →
      ∀ (J : Set E) (x : Space 2), |longitudinal 2 x| ≤ a →
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal 2) J U (time 2 x) M →
      ∀ α : List (Index 2), α.length ≤ 2 → none ∉ α → ‖mixed e α U x‖ ≤ B := by
  have order : 1 + Weights.sob (2+1) ≤ 2*Weights.sob (2+1)+1 := by omega
  obtain ⟨C,hC,embed⟩ := slab_low (E := E) (K := 1) hr hp ha order
  let g := f ∘ longitudinal 2
  have hg : ContDiff ℝ ∞ g := hf.comp (longitudinal 2).contDiff
  have pg (i) : Function.Periodic g ((axes hr period hp).period i) := by
    intro x
    simp only [g,Function.comp_apply,map_add,((axes hr period hp).common_period i).2,add_zero]
  let X : ℝ → Unit → Space 2 := fun s _ => s • e (some 0)
  have chart : Continuous (Function.uncurry X) := continuous_fst.smul continuous_const
  have read (s) : longitudinal 2 (X s ()) = s := by simp [X,longitudinal,e]
  obtain ⟨L,bound⟩ := compact_word_bound e 2 chart (f := g) (t₀ := -a) (t₁ := a)
    (fun _ _ _ => hg.contDiffAt)
  refine ⟨C * Real.sqrt M + max L 0,add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
    (le_max_right _ _),?_⟩
  intro U hu pu J x hx h α hα hn
  have mass := slab_mass_bound hr period hp a hu hf h
  have diff := embed U g hu hg pu pg (time 2 x) x rfl hx α hα hn
  have close := diff.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mass) hC)
  refine (sub_le_iff_le_add.mp (norm_sub_norm_le (mixed e α U x) (mixed e α g x))).trans
    (add_le_add close ?_)
  have eq : g =ᶠ[𝓝 x] fun u => g (u + (X (longitudinal 2 x) () - x)) := by
    apply Eventually.of_forall
    intro u
    simp only [g,Function.comp_apply,map_add,map_sub,read,sub_self,add_zero]
  have jet := (Germ.mixed_eventuallyEq e α eq).eq_of_nhds
  rw [mixed_translate] at jet
  change mixed e α g x = mixed e α g (x + (X (longitudinal 2 x) () - x)) at jet
  rw [add_sub_cancel] at jet
  rw [jet]
  exact (bound α hα _ (abs_le.mp hx) ()).trans (le_max_left _ _)

theorem pass_equation (sys : Branch.Symmetric A D Q Ω) {V : Space 2 → E}
    {x : Space 2} (hx : V x ∈ Ω) {p : Filter ℕ} [p.NeBot] {U : ℕ → Space 2 → E}
    (val : Tendsto (fun i => U i x) p (𝓝 (V x)))
    (diff : Tendsto (fun i => fderiv ℝ (U i) x) p (𝓝 (fderiv ℝ V x)))
    (eq : ∀ i, equation A D (U i) x) : equation A D V x := by
  let F (z : E × (Space 2 →L[ℝ] E)) :=
    z.2 (e none) + A z.1 (z.2 (e (some 0))) +
    ∑ i : Fin 2, D i z.1 (z.2 (e (some i.succ)))
  have h : ContDiffAt ℝ ∞ F (V x,fderiv ℝ V x) := by
    have read (j : Index 2) : ContDiffAt ℝ ∞ (fun z : E × (Space 2 →L[ℝ] E) => z.2 (e j))
        (V x,fderiv ℝ V x) := contDiffAt_snd.clm_apply contDiffAt_const
    exact ((read none).add (((sys.longitudinal _ hx).comp (V x, fderiv ℝ V x) (f := Prod.fst) contDiffAt_fst).clm_apply
      (read (some 0)))).add (ContDiffAt.sum fun i _ =>
        ((sys.transverse i _ hx).comp (V x, fderiv ℝ V x) (f := Prod.fst) contDiffAt_fst).clm_apply (read (some i.succ)))
  have passed := h.continuousAt.tendsto.comp (val.prodMk_nhds diff)
  exact tendsto_nhds_unique_of_eventuallyEq passed tendsto_const_nhds (Eventually.of_forall eq)

end
end Cusp.FullRestart
#print axioms Cusp.FullRestart.full_bounds
#print axioms Cusp.FullRestart.spatial_bounds
#print axioms Cusp.FullRestart.pass_equation
