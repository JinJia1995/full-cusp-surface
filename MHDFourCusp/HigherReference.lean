import MHDFourCusp.RegularDifference
import MHDFourCusp.DifferenceTame
import PeriodicData

/-!
# The high order comparison hypotheses on a regular subgraph

At an event of the perturbed graph the projection to the plane
remains below the reference graph by the prescribed time margin.
The plane projection and each spatial coordinate vector have
operator norm at most one. Thus no dimension factor enters when
passing to ordered spatial words.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε B m L c : ℝ} {k j n : ℕ}
  {τ x : Family → ℝ} {U : PlaneRays.Profile} {z : Point} {V W : Field}

/-- The perturbed field satisfies the physical equation locally at
each evaluation point. Only the lower half of its spatial derivatives
relative to the reference field are subject to a bootstrap bound. -/
structure Higher (k : ℕ) (ε : ℝ) (R : ℝ → ℝ) (θ : ℝ) (V W : Field) : Prop
    extends Bootstrap ε R θ V W where
  regular : under R θ (fun z => ContDiffAt ℝ ∞ V z)
  localEq : under R θ (fun z => ∀ᶠ y in 𝓝 z, SolvesAt V y)
  jets : under R θ (fun z => ∀ j, j ≤ (k+1)/2 → ∀ α : Word j, ‖spaceJet α (V-W) z‖ ≤ 1)

theorem periodic.spaceJet (h : periodic V) (α : Word k) :
    periodic (spaceJet α V) := by
  intro i z
  let p := (2*Real.pi) • vec (.y i)
  have hp : (fun y => V (y+p)) = V := funext (h i)
  have he := StripNorm.mixed_translate Cartesian.e ((List.ofFn α).map some) V p
  rw [hp] at he
  exact congrFun he.symm z

theorem ref_smooth (he : 0 < ε) (h : Regular T U ε) (hr : Interior ε T R)
    (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => ContDiffAt ℝ ∞ (planeLift U) z) :=
  fun s hs y hy => (extracted h (interior_point he (hr.below ht s hs y hy))).1

theorem ref_local (h : Regular T U ε) (hz : PlaneFlow.Below T (planeProj z)) :
    ∀ᶠ y in 𝓝 z, SolvesAt (planeLift U) y := by
  have hU := h.physical (planeProj z) hz
  have hv := hU.diff.continuousAt.preimage_mem_nhds (domain_open.mem_nhds hU.admissible.1)
  have hg := planeProj.continuous.continuousAt (x := z) |>.tendsto
  filter_upwards [hg.eventually hU.ambient,hg.eventually (h.smooth _ hz),hg hv] with y hy hs hw
  have hf : fderiv ℝ (planeLift U) y = (fderiv ℝ U (planeProj y)).comp planeProj := by
    rw [planeLift,fderiv_comp y (hs.differentiableAt (by simp)) planeProj.differentiableAt,
      planeProj.fderiv]
  refine ⟨hw,?_⟩
  simp only [residual,Divergence.dt,Divergence.spatial,Divergence.dx,hf,
    ContinuousLinearMap.comp_apply,planeProj_time,planeProj_long,planeProj_trans]
  rw [Fin.sum_univ_succ]
  simp [hy,planeLift,longitudinal]

theorem jet_le_iterated (α : PressureWord.Word) (hv : ContDiffAt ℝ ∞ V z) :
    ‖PressureWord.jet α V z‖ ≤ ‖iteratedFDeriv ℝ α.length V z‖ := by
  induction α generalizing V with
  | nil => rw [List.length_nil,norm_iteratedFDeriv_zero]; exact le_rfl
  | cons i α ih =>
    let g := ContinuousLinearMap.apply ℝ State (Cartesian.e i)
    have hg : ‖g‖ ≤ 1 := by
      refine g.opNorm_le_bound zero_le_one (fun f => ?_)
      have he : ‖Cartesian.e i‖ = 1 := by
        exact (Pi.norm_single (G := fun _ : Cartesian.Index 2 => ℝ) (i := i) 1).trans norm_one
      calc
        _ ≤ ‖f‖ * ‖Cartesian.e i‖ := f.le_opNorm _
        _ = _ := by rw [he,mul_one,one_mul]
    rw [PressureWord.jet_cons,List.length_cons]
    refine (ih (PressureWord.step_smooth hv i)).trans ?_
    change ‖iteratedFDeriv ℝ α.length (g ∘ fderiv ℝ V) z‖ ≤ _
    rw [g.iteratedFDeriv_comp_left (i := α.length) (hv.fderiv_right (m := ∞) (by simp))
      (WithTop.coe_le_coe.mpr (le_top : (α.length : ℕ∞) ≤ ⊤))]
    refine (g.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_of_le_one_left (norm_nonneg _) hg

theorem spaceJet_le_iterated (α : Word k) (hv : ContDiffAt ℝ ∞ V z) :
    ‖spaceJet α V z‖ ≤ ‖iteratedFDeriv ℝ k V z‖ := by
  let β : PressureWord.Word := (List.ofFn α).map some
  have he : β.length = k := by simp [β]
  have h := jet_le_iterated β hv
  rw [he] at h
  exact h

theorem planeProj_norm : ‖planeProj‖ ≤ 1 := by
  refine planeProj.opNorm_le_bound zero_le_one (fun y => ?_)
  rw [one_mul]
  exact norm_prod_le_iff.mpr ⟨norm_le_pi_norm y none,norm_le_pi_norm y (some 0)⟩

theorem planeLift_le_iterated (i : ℕ) (h : Regular T U ε)
    (hz : PlaneFlow.Below T (planeProj z)) :
    ‖iteratedFDeriv ℝ i (planeLift U) z‖ ≤ ‖iteratedFDeriv ℝ i U (planeProj z)‖ := by
  let S := {p | ContDiffAt ℝ ∞ U p}
  have hs : S ∈ 𝓝 (planeProj z) := h.smooth _ hz
  obtain ⟨s,hs',ho,hx⟩ := mem_nhds_iff.mp hs
  have hd : ContDiffOn ℝ ∞ U s := fun y hy =>
    (show ContDiffAt ℝ ∞ U y from hs' hy).contDiffWithinAt
  have hg := ho.preimage planeProj.continuous
  have he := planeProj.iteratedFDerivWithin_comp_right (i := i) hd ho.uniqueDiffOn
    hg.uniqueDiffOn hx (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))
  rw [iteratedFDerivWithin_of_isOpen i hg (show z ∈ planeProj ⁻¹' s from hx),
    iteratedFDerivWithin_of_isOpen i ho hx] at he
  rw [planeLift,he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) planeProj_norm

theorem ref_jets (he : 0 < ε) (he' : ε ≤ 1) (g : Reference k ε B m L n T U τ x)
    (h : Regular T U ε) (hr : Interior ε T R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => ∀ j ≤ k+1, ∀ α : Word j,
      ‖spaceJet α (planeLift U) z‖ ≤ L*(ε^(102*(k+1)))⁻¹) := by
  intro s hs y hy j hj α
  have hb := hr.below ht s hs y hy
  have hz := interior_point he hb
  have hL : 0 ≤ L :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (g.state _ hz)) he
  refine ((spaceJet_le_iterated α (ref_smooth he h hr ht s hs y hy)).trans
    (planeLift_le_iterated j h hz)).trans ?_
  exact (g.derivatives _ le_rfl _ hb j hj).trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos he _) (pow_le_pow_of_le_one he.le he' (by omega))) hL)

/-- A single reference constant and a single polynomial exponent work for
all commutation orders up to k. The first derivative retains the
logarithmically integrable coefficient independently of k. -/
theorem higher_input (he : 0 < ε) (he' : ε ≤ 1) (hl : ε^2+L*ε ≤ c)
    (g : Reference k ε B m L n T U τ x) (h : Regular T U ε)
    (hr : Interior ε T R) (b : Higher k ε R θ V (planeLift U)) (hj : j ≤ k) :
    under R θ (fun z => JetInput (Metric.closedBall rest c) j (102*(k+1)) L V
      (planeLift U) z ε (majorant ε (B+1) τ (clock z))) := by
  have nb := nearby he he' hl g h hr b.toBootstrap
  intro s hs y hy
  exact ⟨he,he',(norm_nonneg _).trans (nb.left s hs y hy 0),
    nb.perturbed.values s hs y hy,nb.background.values s hs y hy,
    b.regular s hs y hy,ref_smooth he h hr b.time s hs y hy,
    b.localEq s hs y hy,ref_local h (interior_point he (hr.below b.time s hs y hy)),
    nb.left s hs y hy,nb.right s hs y hy,
    fun i _ hi => ref_jets he he' g h hr b.time s hs y hy i (by omega),
    fun i hi => b.jets s hs y hy i (by omega)⟩

end MHDFourCusp.MHD.CartesianEnergy

