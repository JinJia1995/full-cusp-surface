import MHDFourCusp.GeneralReserve
import MHDFourCusp.GeneralPlaneFour
import MHDFourCusp.GeneralPlaneShared
import MHDFourCusp.CuspQuadratic

/-!
# The remaining-time bound on each actual ray

The terminal quadratic estimate supplies the short part of the
argument. This gives a single constant for the preceding part of
all four strips, independent of the order of the impacts.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background Profile X α)
open PlaneFlow (Below Point)
open Interaction (spacing)
open scoped ContDiff

variable {b ε A s W L E r C t a x v y : ℝ} {i : Family}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile}

theorem PlaneFace.near_reserve (h : PlaneFace i b d A s W E 1 r C ε R U t a x)
    (hv : v < t) (ht : d.time ε - 1 < v) (hy : y ∈ Icc (d.a₀-r) (d.a₀+r)) :
    d.k/2 * (ε*(t-v)) ≤ spacing (X U i) (v,y) := by
  obtain ⟨J,_,_,_,_,_,_,past,_,reg,cusp,_⟩ := h.cusp
  have time := (cusp.temporal reg ⟨ht.le,hv.le⟩ hy).1
  have low := (mul_nonneg (div_pos d.curvature_pos (by norm_num : (0:ℝ)<4)).le
    (sq_nonneg _)).trans (cusp.spatial reg hy).1
  rw [past.spacing v hv] at time
  change ε*d.k/2*(t-v) ≤ spacing (X U i) (v,y) - J t y at time
  linarith only [time,low]

def RayReserve (U : Profile) (A s ε B : ℝ) (t : Family → ℝ) : Prop :=
  ∀ i v y, s ≤ v → v < t i → |y| ≤ A →
    ε*(t i-v) ≤ B * spacing (X U i) (v,y)

theorem ray_reserve {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D : ℝ}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) (hl : 0 < L) (hr : 0 < r) :
    ∃ B > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p W E C K R U t y x,
      FourPlane (b p) (φ p) (timingData (hb p) (hm p))
        A s W L E 1 r C ε K R U t y x → RayReserve U A s ε B t := by
  obtain ⟨E',hE,_,_,rates⟩ := terminal_rays hb hc hm hf hd hs ha ht hl.le
  have ad : D ≤ A := by linarith only [hd,ha]
  have pos : 0 < s := by linarith only [hd,ad,ht]
  obtain ⟨η,Q,hη,_,base⟩ := control hb hc hs hm hf (S := Icc (-A) A)
    isCompact_Icc (convex_Icc _ _) (Icc_subset_Icc (neg_le_neg ad) ad)
  let d := fun i p => timingData (hb p) (hm p) i
  have cont := timing_continuous hb hc hs hm hf
  choose fee positive get using fun i =>
    Endpoint.reserve (d := d i) (cont i).1 (cont i).2.2.1 (cont i).2.2.2.2
      (fun p => (base i p).1) hη hE.le hl hr
  have le (i) : fee i ≤ ∑ j, fee j :=
    Finset.single_le_sum (f := fee) (fun j _ => (positive j).le) (Finset.mem_univ i)
  refine ⟨_,(positive .rightFast).trans_le (le _),?_⟩
  filter_upwards [rates,eventually_all.mpr get,self_mem_nhdsWithin] with ε jet use he
    p W E C K R U t y x g i v a₀ late before label
  have hε : 0 < ε := he
  have hp := (pos.trans_le late).le
  have h := g.face i
  have hit := h.attained v a₀ ⟨hp,before⟩ label
  obtain ⟨j,_,approx,_⟩ := jet p R U g.patch g.cap i (v,a₀) hit late label
  have cap : ε*v ≤ L := (le_div_iff₀' hε).mp
    (before.le.trans (h.top.symm.trans_le (g.cap _)))
  exact (use i p v a₀ _ (t i) (abs_le.mp label) hp cap before h.interval.2 approx j.le
    (fun hh hy => h.near_reserve before hh hy)).trans (mul_le_mul_of_nonneg_right (le i) j.le)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneFace.near_reserve
#print axioms MHDFourCusp.MHD.General.ray_reserve
