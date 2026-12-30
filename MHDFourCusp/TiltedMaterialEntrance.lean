import MHDFourCusp.TiltedMaterialPrefix

/-!
# From the incoming pressure jets to the material box

On the short window, the undivided tilt is O(ε⁵) or smaller. Pull
the first jet back to physical pressure coordinates before comparing
it with the entrance: in particular the time component is divided
by the lapse. Its spacing component gives the compression estimate.
-/
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open LowerMaterial
open PressureRows (Axis dy db HasD)
open PressureEnergy (Box)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

theorem short_profile_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles)
    {X : Set Point} (hX : IsCompact X) (D : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (2+C*(D+2))*ε^3 ≤ 1 ∧ 2*(C*ε^5) ≤ 1/4 ∧
      ∀ ψ, Ξ.Mem ψ → ∀ x ∈ X, |t x| ≤ 2*ε^50 →
        1/2 ≤ lowerLapse ψ ε x ∧ ∀ i : Axis, |lowerClockSlope t (lowerLapse ψ ε) x i| ≤ C*ε^5 := by
  obtain ⟨G,hG,hg⟩ := Ξ.jet_bound 1 hX
  let B := G
  let C := 2*B
  have hB : 0 ≤ B := hG
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hB
  refine ⟨C,hC,?_⟩
  have hs : ∀ᶠ ε : ℝ in 𝓝 0, (2+C*(D+2))*ε^3 < 1 :=
    (show ContinuousAt (fun ε : ℝ => (2+C*(D+2))*ε^3) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have hu : ∀ᶠ ε : ℝ in 𝓝 0, 2*(C*ε^5) < 1/4 :=
    (show ContinuousAt (fun ε : ℝ => 2*(C*ε^5)) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have hl : ∀ᶠ ε : ℝ in 𝓝 0, ε*G < 1/2 :=
    (show ContinuousAt (fun ε : ℝ => ε*G) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,hs.filter_mono nhdsWithin_le_nhds,
    hu.filter_mono nhdsWithin_le_nhds,hl.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with ε he hs' hu' hl' he₁
  change 0 < ε at he
  change ε < 1 at he₁
  refine ⟨hs'.le,hu'.le,?_⟩
  intro ψ hmem x hx htx
  constructor
  · have h : |ε * ψ x| ≤ ε*G := by
      rw [abs_mul,abs_of_pos he,← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg ψ hmem x hx [] (by simp)) he.le
    unfold lowerLapse
    linarith only [neg_le_abs (ε * ψ x),h,hl']
  · intro i
    have hd : |PressureRows.D (dy i) ψ x| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact hg ψ hmem x hx [sideIndex i] le_rfl
    rw [lowerClockSlope,lowerLapse_derivative ψ ε x _ (hmem.smooth.differentiable (by simp) x),
      abs_mul,abs_mul,abs_of_pos he]
    calc
      _ ≤ 2*ε^50 * (ε*B) := mul_le_mul htx (mul_le_mul_of_nonneg_left hd he.le)
        (by positivity) (by positivity)
      _ = C*ε^51 := by unfold C; ring
      _ ≤ C*ε^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one he.le he₁.le (by decide)) hC

theorem short_profile_uniform (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    {X : Set Point} (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) (D : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (2+C*(D+2))*ε^3 ≤ 1 ∧ 2*(C*ε^5) ≤ 1/4 ∧
      ∀ x ∈ X, |t x| ≤ 2*ε^50 →
        1/2 ≤ lowerLapse ψ ε x ∧ ∀ i : Axis, |lowerClockSlope t (lowerLapse ψ ε) x i| ≤ C*ε^5 := by
  obtain ⟨C,hC,h⟩ := short_profile_family t (.fixed ψ hψ) hX D
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with ε hε
  exact ⟨hε.1,hε.2.1,hε.2.2 ψ (ClockProfiles.fixed_mem ψ hψ)⟩

variable {k : Cut} {b : Box} {w : RowBounds} {m : ℝ → ℝ}
    {x : Point} {ψ : Point → ℝ} {X : Set Point} {W : Set Q}
    {ε M L c P A H R D V ρ B₀ G₀ L₁ H₁ Λ ν₀ Δ r C : ℝ}

/-- Entrance-relative coordinates fix the incoming point uniquely at
the same pressure label and transverse coordinate. -/
def entry (k : Cut) (x : Point) := x + (-k.t x) • dt

structure Incoming (k : Cut) (x : Point) (ε D c r : ℝ) : Prop where
  smooth : Smooth k.q (k.F (k.entry x))
  low : SmallCoefficient.Low k.q (k.F (k.entry x)) ε D
  state : dist (k.q.U (k.F (k.entry x))) MHD.rest + ε^2 ≤ r
  tilt : ‖k.G.fields.K (k.F (k.entry x))‖ + ε^2 ≤ 1
  rate : c*ε + ε^2 ≤ - Top.dJ k.q (k.F (k.entry x)) .t

def FirstDrift (k : Cut) (x : Point) (ε : ℝ) : Prop :=
  ∀ β : Word, β.length ≤ 1 →
    ‖jet β (state k.q ∘ k.F) x - jet β (state k.q ∘ k.F) (k.entry x)‖ ≤ ε^5

theorem physical_from_entry (hp : k.g = lowerLapse ψ ε) (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ i : Axis, k.t (dy i) = 0)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hsmall : (2+C*(D+2))*ε^3 ≤ 1) (hl : 1/2 ≤ k.g x)
    (ha : ∀ i : Axis, |k.a x i| ≤ C*ε^5)
    (hs : Smooth k.q (k.F x)) (hi : k.Incoming x ε D c r) (hd : k.FirstDrift x ε) :
    SmallCoefficient.Low k.q (k.F x) ε (D+1) ∧
    dist (k.q.U (k.F x)) MHD.rest ≤ r ∧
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
    exact (dist_triangle _ (k.q.U (k.F x₀)) _).trans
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
constructor and then in the transport and background identities. -/
theorem material_box_from_entry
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
    (hspeed : ∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4)
    (hx : b.On (fun x => x ∈ X)) (hs : b.On (fun x => |k.t x| ≤ 2*ε^50))
    (hi : b.On (fun x => k.Incoming x ε D c r)) (hd : b.On (fun x => k.FirstDrift x ε))
    (hj : b.On (fun x => k.PressureJets w x (m (x none)) ε V ρ))
    (hplan : LowerMatrix.Plan G₀ L₁ H₁ c (LowerMatrix.jointThreshold
      (max Λ (w.materialHeight A P H L R)) A (k.inputCost P M L)
      (k.coefficientBudget w M L P) (metricCost M L)) ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (hlabel : b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2)) :
    k.MaterialBox b w m ε M L c P A H (D+1) R := by
  have hg s hs' z hz := hclock _ (hx s hs' z hz) (hs s hs' z hz)
  have hphys s hs' z hz := physical_from_entry hp hψ htime hnormal ht hb hy he he₁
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

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.short_profile_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.physical_from_entry
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.material_box_from_entry

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.short_profile_family
