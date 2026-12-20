import FriedrichsNativeRegularStep
import FullCuspRestartLimit
import FullCuspRestartBounds

/-! Uniform classical restart for periodic initial data obtained by
smooth approximation. The time interval and compact range are chosen
before the initial time, the sequence and the region of trace convergence. -/
namespace Cusp.FullRestart
open Set Filter MeasureTheory Strip Cartesian Chain StripNorm SimpleWave
open scoped ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
theorem native_restart
    {R : ℝ} (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (Q : E → Cusp.LocalEnergy.Form E)
    {Ω G H : Set E} (sys : Cusp.Branch.Symmetric A D Q Ω)
    (hG : IsOpen G) (hGΩ : G ⊆ Ω) (hH : IsCompact H) (hHG : H ⊆ G)
    (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (hFlat : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (C : ℝ) (hC : 0 ≤ C) :
    let ax := axes hr period hp
    let m := cylinderVolume hr period hp
    let base := f ∘ longitudinal 2
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set E, IsCompact J ∧ J ⊆ G ∧
      ∀ s : ℝ, ∀ g : ℕ → Space 2 → E, (∀ i, ContDiff ℝ ∞ (g i)) →
      (∀ i j, Function.Periodic (g i) (ax.period j)) →
      (∀ i, SliceBound ax m base H (g i) s C) → ∃ V : Space 2 → E,
        (∀ x, time 2 x ∈ Ioo (s-r) (s+r) → V x ∈ J ∧ ContDiffAt ℝ 1 V x ∧ equation A D V x) ∧
        (∀ x, time 2 x = s → ∀ v, Tendsto (fun i => g i x) atTop (𝓝 v) → V x = v) ∧
        ∀ j, Function.Periodic V (ax.period j) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨r,hpos,J,hJ,hJG,T,_,solve⟩ := LocalConstruction.native_regular_step
    hr period hp A D Q sys hG hGΩ hH hHG f hf hFlat C hC
  dsimp only
  refine ⟨r,hpos,J,hJ,hJG,?_⟩
  intro s g smooth per hgb
  choose U step using fun i => solve s (g i) (smooth i) (per i) (hgb i)
  let S := (time 2) ⁻¹' Ioo (s-r) (s+r)
  have hS : IsOpen S := isOpen_Ioo.preimage (time 2).continuous
  have states (i) (x) (hx : x ∈ S) : U i x ∈ J :=
    mem_of_cylinder hr hp (step i).per x ((step i).bounded _ (Ioo_subset_Icc_self hx)).1
  have law (i) (x) (hx : x ∈ S) : equation A D (U i) x := (step i).equation x hx
  have bound (x) (hx : x ∈ S) : ∃ L : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖fderiv ℝ (U i) y‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ (U i)) y‖ ≤ L := by
    let a := |longitudinal 2 x| + 1
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨B,hB,spatial⟩ := spatial_bounds hr period hp hf ha T
    obtain ⟨L,full⟩ := full_bounds sys hJ (hJG.trans hGΩ) hB
    refine ⟨L,?_⟩
    have near : ∀ᶠ y in 𝓝 x, |longitudinal 2 y| < a :=
      (longitudinal 2).continuous.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hS.eventually_mem hx,near] with y hy hay i
    exact full (U i) (step i).smooth y (states i y hy) ((hS.eventually_mem hy).mono (law i))
      (spatial _ (step i).smooth (step i).per J y hay.le
        ((step i).bounded _ (Ioo_subset_Icc_self hy)))
  obtain ⟨p,hp'⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let V x := limUnder (p : Filter ℕ) (fun i => U i x)
  refine ⟨V,?_,?_,?_⟩
  · intro x hx
    obtain ⟨inside,reg,val,diff⟩ := strip_limit p U (fun i => (step i).smooth)
      hJ hS states bound x hx
    exact ⟨inside,reg,pass_equation sys (hGΩ (hJG inside)) val diff (fun i => law i x hx)⟩
  · intro x hx v hv
    have lim : Tendsto (fun i => U i x) p (𝓝 v) :=
      (hv.mono_left hp').congr' (Eventually.of_forall fun i => ((step i).trace x hx).symm)
    exact lim.limUnder_eq
  · intro j x
    exact congrArg (limUnder (p : Filter ℕ)) (funext fun i => (step i).per j x)

end
end Cusp.FullRestart
#print axioms Cusp.FullRestart.native_restart
