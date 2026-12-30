import MHDFourCusp.TiltedMovingBranch

/-!
# Uniform wave direction test for actual contact parameters

The positive group factor and the signed branch inequalities are
consequences of the common rest neighborhood. Its size is chosen
before the perturbation, angular support or terminal label.
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Eigen Args)
open Collar (fixedEigen)
open scoped ContDiff

theorem group_near (i : Family) :
    ∀ᶠ y : Args × Angles in 𝓝 ((MHD.rest,0),0),
      1/2 < groupFactor (fixedEigen i) y.1 y.2 ∧ groupFactor (fixedEigen i) y.1 y.2 < 3/2 := by
  let o : Args × Angles := ((MHD.rest,0),0)
  let f := fun y : Args × Angles => groupFactor (fixedEigen i) y.1 y.2
  have reg : ContDiffAt ℝ ∞ (fixedEigen i).speed o.1 :=
    (Terminal.fixedSelection i).branch.smooth.self_of_nhds.1
  have id : ContDiffAt ℝ ∞ (fun y : Args × Angles => y) o := contDiffAt_id
  have d := (reg.fderiv_right (m := ∞) (by simp)).comp o id.fst
  have h : ContDiffAt ℝ ∞ f o :=
    contDiffAt_const.add (d.clm_apply (contDiffAt_const.prodMk id.snd))
  have eq : f o = 1 := by
    change 1 + fderiv ℝ (fixedEigen i).speed o.1 (0 : Args) = 1
    rw [map_zero,add_zero]
  exact (continuousAt_const.eventually_lt h.continuousAt (show (1:ℝ)/2 < f o by rw [eq]; norm_num)).and
    (h.continuousAt.eventually_lt continuousAt_const (show f o < (3:ℝ)/2 by rw [eq]; norm_num))

theorem nearby (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Args, ∀ w : Angles,
      dist x (MHD.rest,0) ≤ ε^5+M*ε → ‖w‖ ≤ ε →
      let e := fixedEigen i
      x.1 ∈ Ω ∧ e.Regular x ∧
      LinearMap.ker (e.M x).toLinearMap = Submodule.span ℝ ({e.vector x} : Set State) ∧
      0 < i.sign * relative e x ∧
      0 < i.branch * ((relative e x)^2 - alfvenSq (unit x.2) x.1) ∧
      1/2 < groupFactor e x w ∧ groupFactor e x w < 3/2 := by
  let o : Args := (MHD.rest,0)
  have pos : ∀ᶠ x : Args in 𝓝 o, x.1 ∈ Ω :=
    (continuous_fst.tendsto o).eventually (domain_open.mem_nhds rest_oblique.1)
  have data := ((Terminal.fixedSelection i).branch.smooth.and pos).and (branch_sign i)
  have project := (continuous_fst.tendsto (o,(0:Angles))).eventually data
  obtain ⟨δ,hδ,room⟩ := Metric.eventually_nhds_iff.mp (project.and (group_near i))
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5+M*ε < δ :=
    (show ContinuousAt (fun s : ℝ => s^5+M*s) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hδ)
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT hδ] with ε he small
  intro x w hx hw e
  have mem : dist (x,w) (o,(0:Angles)) < δ := by
    rw [Prod.dist_eq,dist_zero_right]
    exact max_lt (hx.trans_lt he) (hw.trans_lt small.2)
  obtain ⟨⟨⟨⟨_,_,reg,simple⟩,safe⟩,sgn,gap⟩,factor⟩ := room mem
  exact ⟨safe,reg,simple,sgn,gap,factor⟩

theorem gradient_le {T : Angles → ℝ} {z : Angles} {κ ε : ℝ}
    (he : ε ∈ Ioo 0 1) (small : κ ≤ 1/12)
    (h : ‖fderiv ℝ T z‖ ≤ 4*κ*ε^50) : ‖angularGradient T z‖ ≤ ε := by
  have cap := mul_le_mul_of_nonneg_right
    (show 4*κ ≤ 1 by linarith only [small]) (pow_pos he.1 50).le
  have pow : ε^50 ≤ ε := by
    simpa using pow_le_pow_of_le_one he.1.le he.2.le (show 1 ≤ 50 by decide)
  apply (pi_norm_le_iff_of_nonneg he.1.le).mpr
  intro j
  have one : ‖(Pi.single j 1 : Angles)‖ = 1 :=
    (Pi.norm_single (G := fun _ : Fin 2 => ℝ) (i := j) 1).trans norm_one
  exact ((fderiv ℝ T z).le_opNorm (Pi.single j 1)).trans
    (by rw [one,mul_one]; linarith only [h,pow,cap])

#print axioms nearby
#print axioms gradient_le
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
end
