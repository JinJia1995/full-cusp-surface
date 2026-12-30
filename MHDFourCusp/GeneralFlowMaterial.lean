import MHDFourCusp.TiltedMaterialEntrance
import MHDFourCusp.GeneralBackground

/-!
# Material estimates uniform along the background segment
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open LowerMaterial
open PressureRows (Axis dy db HasD)
open PressureEnergy (Box)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff


open General (fields uniform_zone one_mem_fields)

/-- The speed reserve is measured from the whole compact set of backgrounds. -/
def fieldDistance (u : State) := Metric.infDist u (General.background '' fields)

theorem fieldDistance_le (u : State) {b : ℝ} (h : b ∈ fields) :
    fieldDistance u ≤ dist u (General.background b) :=
  Metric.infDist_le_dist_of_mem (mem_image_of_mem General.background h)

theorem field_triangle (u v : State) : fieldDistance u ≤ dist u v + fieldDistance v := by
  rw [add_comm]
  exact Metric.infDist_le_infDist_add_dist

theorem material_speed_radius_fields :
    ∃ r > (0:ℝ), ∀ u : State, fieldDistance u ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4 := by
  obtain ⟨r,hr,_,_,zone⟩ := uniform_zone
  refine ⟨r/2,half_pos hr,fun u hu j => ?_⟩
  have ne : (General.background '' fields).Nonempty :=
    ⟨_,mem_image_of_mem General.background one_mem_fields⟩
  obtain ⟨_,⟨b,hb,rfl⟩,h⟩ := (Metric.infDist_lt_iff ne).mp (hu.trans_lt (half_lt_self hr))
  exact ((zone b hb (Metric.mem_closedBall.mpr h.le)).2.1 j).le

variable {k : Cut} {b : Box} {w : RowBounds} {m : ℝ → ℝ}
    {x : Point} {ψ : Point → ℝ} {X : Set Point} {W : Set Q}
    {ε M L c P A H R D V ρ B₀ G₀ L₁ H₁ Λ ν₀ Δ r C : ℝ}

structure FieldIncoming (k : Cut) (x : Point) (ε D c r : ℝ) : Prop where
  smooth : Smooth k.q (k.F (k.entry x))
  low : SmallCoefficient.Low k.q (k.F (k.entry x)) ε D
  state : fieldDistance (k.q.U (k.F (k.entry x))) + ε^2 ≤ r
  tilt : ‖k.G.fields.K (k.F (k.entry x))‖ + ε^2 ≤ 1
  rate : c*ε + ε^2 ≤ - Top.dJ k.q (k.F (k.entry x)) .t

theorem physical_from_entry_fields (hp : k.g = lowerLapse ψ ε) (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ i : Axis, k.t (dy i) = 0)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hsmall : (2+C*(D+2))*ε^3 ≤ 1) (hl : 1/2 ≤ k.g x)
    (ha : ∀ i : Axis, |k.a x i| ≤ C*ε^5)
    (hs : Smooth k.q (k.F x)) (hi : k.FieldIncoming x ε D c r) (hd : k.FirstDrift x ε) :
    SmallCoefficient.Low k.q (k.F x) ε (D+1) ∧
    fieldDistance (k.q.U (k.F x)) ≤ r ∧
    (∀ i, |k.G.fields.K (k.F x) i| ≤ 1) ∧ c*k.g x*ε ≤ k.compression x := by
  let x₀ := k.entry x
  have ht₀ : k.t x₀ = 0 := by simp [x₀,entry,ht]
  have hg := profile_smooth hp hψ
  have hgt (y : Point) (s : ℝ) : k.g (y + s • dt) = k.g y := by
    rw [hp,lowerLapse,lowerLapse,htime]
  have hgb (y : Point) (s : ℝ) : k.g (y + s • db) = k.g y := by
    rw [hp,lowerLapse,lowerLapse,hnormal]
  have hgd (y : Point) := invariant_derivative k.g y dt (hg.differentiable (by simp) y) (hgt y)
  obtain ⟨hz,hgrad⟩ := entrance_lower_physical_change k.q k.t k.d₀ k.g x₀ x
    he he₁ hD hC hsmall ht hb hy ht₀ (hgt x _) hl
    (fun y _ => ⟨hg.differentiable (by simp) y,hgd y,
      invariant_derivative k.g y db (hg.differentiable (by simp) y) (hgb y)⟩)
    ha hi.smooth.valid hs.valid hi.low hd
  refine ⟨hi.low.change he he₁ hz hgrad,?_,?_,?_⟩
  · have h : dist (k.q.U (k.F x)) (k.q.U (k.F x₀)) ≤ ε^2 := by
      rw [dist_eq_norm]
      exact (norm_fst_le (state k.q (k.F x) - state k.q (k.F x₀))).trans hz
    exact (field_triangle _ (k.q.U (k.F x₀))).trans
      ((add_le_add h le_rfl).trans ((add_comm _ _).le.trans hi.state))
  · have h : ‖k.G.fields.K (k.F x) - k.G.fields.K (k.F x₀)‖ ≤ ε^2 :=
      (norm_snd_le _).trans ((norm_fst_le _).trans ((norm_snd_le
        (state k.q (k.F x) - state k.q (k.F x₀))).trans hz))
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans
      ((sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans h)).trans hi.tilt)
  · have htime' : |Top.dJ k.q (k.F x) .t - Top.dJ k.q (k.F x₀) .t| ≤ ε^2 := by
      rw [SmallChange.spacing hs,SmallChange.spacing hi.smooth,← Real.norm_eq_abs]
      exact (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_snd_le
        (gradient (state k.q) (k.F x) none - gradient (state k.q) (k.F x₀) none)).trans
        (hgrad none)))
    have hfall : c*ε ≤ - Top.dJ k.q (k.F x) .t := by
      have h := (le_abs_self _).trans htime'
      have h₀ : c*ε + ε^2 ≤ - Top.dJ k.q (k.F x₀) .t := hi.rate
      linarith only [h,h₀]
    have hF : HasD x dt k.F (k.g x • dt) := by
      simpa only [F,affineClock,add_zero] using
        (PressureRows.clockChange_time k.t dt k.g x (hg.differentiable (by simp) x)
          ht (hgd x)).add (HasD.const x dt k.d₀)
    have hcomp := (HasD.eval (hs.valid.J_D dt).diff (k.g x • dt)).comp hF
    have hJ : PressureRows.D dt (k.q.J ∘ k.F) x =
        k.g x * PressureRows.D dt k.q.J (k.F x) := by
      simpa only [PressureRows.D,map_smul,smul_eq_mul] using hcomp.value
    have hdt : Top.dJ k.q (k.F x) .t = PressureRows.D dt k.q.J (k.F x) :=
      PressureEnergy.partial_eq (hs.valid.J_D dt).diff .t
    change c*k.g x*ε ≤ -PressureRows.D dt (k.q.J ∘ k.F) x
    rw [hJ,← hdt,← mul_neg,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hfall (by linarith only [hl]) |>.trans_eq (mul_comm _ _)

/-- The common multiplier is used twice: first in the native regularity
constructor and then in the transport and General.background identities. -/
theorem material_box_from_entry_fields
    (hw : w.Calibration k.t ψ X W k.N M L P A H R (D+1) V ρ B₀)
    (hp : k.g = lowerLapse ψ ε) (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ i : Axis, k.t (dy i) = 0)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : k.q.e = w.e.scaled ε) (hN : 1 ≤ k.N)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hsmall : (2+C*(D+2))*ε^3 ≤ 1) (htilt : 2*(C*ε^5) ≤ 1/4)
    (hclock : ∀ x ∈ X, |k.t x| ≤ 2*ε^50 →
      1/2 ≤ k.g x ∧ ∀ i : Axis, |k.a x i| ≤ C*ε^5)
    (hspeed : ∀ u : State, fieldDistance u ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4)
    (hx : b.On (fun x => x ∈ X)) (hs : b.On (fun x => |k.t x| ≤ 2*ε^50))
    (hi : b.On (fun x => k.FieldIncoming x ε D c r)) (hd : b.On (fun x => k.FirstDrift x ε))
    (hj : b.On (fun x => k.PressureJets w x (m (x none)) ε V ρ))
    (hplan : LowerMatrix.Plan G₀ L₁ H₁ c (LowerMatrix.jointThreshold
      (max Λ (w.materialHeight A P H L R)) A (k.inputCost P M L)
      (k.coefficientBudget w M L P) (metricCost M L)) ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (hlabel : b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2)) :
    k.MaterialBox b w m ε M L c P A H (D+1) R := by
  have hg s hs' z hz := hclock _ (hx s hs' z hz) (hs s hs' z hz)
  have hphys s hs' z hz := physical_from_entry_fields hp hψ htime hnormal ht hb hy he he₁
    hD hC hsmall (hg s hs' z hz).1 (hg s hs' z hz).2 (hj s hs' z hz).chart.self_of_nhds
    (hi s hs' z hz) (hd s hs' z hz)
  have hv s hs' z hz := hspeed _ (hphys s hs' z hz).2.1
  refine material_box ?_ (profile_smooth hp hψ) (fun s h z hz => (hj s h z hz).chart)
    (fun s h z hz => (hg s h z hz).1) (fun s h z hz => (hphys s h z hz).1)
    hH (by positivity) hw.derivatives
    (fun s h z hz => (hv s h z hz 0).trans (by norm_num))
    (fun s h z hz => (hphys s h z hz).2.2.1) (fun s h z hz => (hphys s h z hz).2.2.2)
    hw.separation hplan hν hcut hlabel
  intro s h z hz
  exact regular_from_jets hw hp hψ htime hnormal ht hb hy he he₁ heq hN hplan hν hcut
    (hx s h z hz) (hg s h z hz).1 ((axis_two (hg s h z hz).2).trans htilt)
    (hv s h z hz) (hphys s h z hz).2.2.1 (hphys s h z hz).1 (hj s h z hz)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fieldDistance_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.field_triangle
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.material_speed_radius_fields
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.physical_from_entry_fields
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.material_box_from_entry_fields
