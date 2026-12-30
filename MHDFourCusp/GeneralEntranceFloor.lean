import MHDFourCusp.GeneralEntrancePrefix

/-!
# A sharp affine lower bound with no assumption about the minimizing label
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
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryFloor) "Σ₁" => Sample c i B J N k n

theorem extrapolate_lower (s : Σ₁) (hs : s.t-s.u ≤ s.ε) :
    -(B*s.ε^2*(s.t-s.u)) ≤ extrapolate s.t (spacing s.ray) (s.u,s.a₀) := by
  let f := extrapolate s.t (spacing s.ray)
  have width : s.t-s.w ≤ s.u :=
    (sub_le_sub_left s.ready.inlet.radius.2 _).trans s.time.1.le
  have label : |s.a₀-s.a| ≤ s.w := (s.ready.inlet.original s.old).1
  have top : Tendsto (fun y : ℝ => y) (𝓝[<] s.t) (𝓝 s.t) := nhdsWithin_le_nhds
  have l : Tendsto (fun v => -(B*s.ε^2*(v-s.u))-(s.t-v)*(B*s.ε))
      (𝓝[<] s.t) (𝓝 (-(B*s.ε^2*(s.t-s.u)))) := by
    simpa only [sub_self,zero_mul,sub_zero] using
      (((top.sub_const s.u).const_mul (B*s.ε^2)).neg.sub
        ((tendsto_const_nhds (x := s.t) |>.sub top).mul_const (B*s.ε)))
  refine le_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsLT s.old.1.2] with v hv
  have test (y) (hy : y ∈ Icc s.u v) := s.old_taylor_bounds (v := y) (y := s.a₀)
    ⟨width.trans hy.1,hy.2.trans_lt hv.2⟩ label ((sub_le_sub_left hy.1 _).trans hs)
  have hd (y) (hy : y ∈ Icc s.u v) :
      HasDerivWithinAt (fun z => f (z,s.a₀)) (Mixed.time f (y,s.a₀)) (Icc s.u v) y :=
    (HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f (y,s.a₀))
      (f := fun z : ℝ => (z,s.a₀)) y (test y hy).1.hasFDerivAt
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s.a₀))).hasDerivWithinAt
  have dist := (convex_Icc s.u v).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy => by rw [Real.norm_eq_abs]; exact (test y hy).2.2)
    (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv.1.le)] at dist
  obtain ⟨_,_,_,gap,mix,_⟩ := s.ready.inlet.band.strip v
    ⟨width.trans hv.1.le,hv.2⟩ _ label
  have speed : |Mixed.time (spacing s.ray) (v,s.a₀)| ≤ B*s.ε :=
    mix .spacingTime 0 0 (Nat.zero_le _)
  have lo : -(s.t-v)*(B*s.ε) ≤ f (v,s.a₀) := by
    change (-(s.t-v))*(B*s.ε) ≤ spacing (X s.U i) (v,s.a₀) +
      (s.t-v)*Mixed.time (spacing s.ray) (v,s.a₀)
    linarith only [gap,mul_le_mul_of_nonneg_left (abs_le.mp speed).1 (sub_pos.mpr hv.2).le]
  change -(B*s.ε^2*(v-s.u))-(s.t-v)*(B*s.ε) ≤ f (s.u,s.a₀)
  linarith only [lo,(abs_le.mp dist).2]

theorem intercept_lower (s : Σ₁) (hk : 2 ≤ k) (hn : 3 ≤ n) (hJ : 1 < J)
    (hs : s.t-s.u ≤ s.ε) {A : ℝ} (hA : |step normalIndex s.slip s.target| ≤ A*s.ε^2) :
    -((4*J*B+A)*s.ε^2*(s.t-s.u)) ≤
      s.thickness s.target + (s.t-s.u)*step none s.thickness s.target := by
  rw [s.intercept hk hn hJ]
  have h := mul_le_mul_of_nonneg_left (s.extrapolate_lower hs) (inv_pos.mpr s.divisor_pos).le
  have t := mul_le_mul_of_nonneg_right (abs_le.mp s.inverse_cost).2
    (mul_nonneg (mul_nonneg s.ready.inlet.price.le (sq_nonneg s.ε)) s.remaining.le)
  linarith only [h,t,mul_le_mul_of_nonneg_left (abs_le.mp hA).2 s.remaining.le]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.extrapolate_lower
#print axioms MHDFourCusp.MHD.General.Entry.Sample.intercept_lower
