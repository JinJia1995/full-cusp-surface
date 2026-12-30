import MHDFourCusp.TiltedJointCanonicalCenter

/-!
# The center test from physical entrance data

The normalized displacement controls both the physical state and the
graph tilt, without a factor of inverse amplitude. Hence the physical
speed ball, the eigenvalue drift estimate and the multiplier bound all
hold on a trial prefix. The smooth prescribed profile pays for the
lapse and the transverse clock slope on a fixed compact parent.
-/
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (Axis dy Eigen clockChange)
open Divergence (dt)
open Recovery.Product (actual_clock_d_bound)
open scoped ContDiff

/-- Common lapse and slope bounds. Only the zeroth and two angular
first derivatives of the profile enter this threshold. -/
theorem center_profile_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles)
    (d : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^4 ≤ r/2 ∧ ε^4 ≤ 1/2 ∧ 3*ε^50 ≤ 1 ∧
      ∀ ψ, Ξ.Mem ψ → ∀ x ∈ entryParent d, 1/2 ≤ lowerLapse ψ ε x ∧
        ∑ j, |lowerClockSlope t (lowerLapse ψ ε) x j| ≤ 1/4 := by
  obtain ⟨C,hC,bound⟩ := Ξ.jet_bound 1 (entryParent_compact d)
  obtain ⟨S,hS⟩ := (entryParent_compact d).exists_bound_of_continuousOn t.continuous.continuousOn
  let G := C + (S*C + S*C)
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε^4 < min (r/2) (1/2) ∧ 3*ε^50 < 1 ∧ ε*G < 1/4 :=
    ((show ContinuousAt (fun x : ℝ => x^4) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt_min (half_pos hr) (by norm_num : (0:ℝ) < 1/2))).and
      (((show ContinuousAt (fun x : ℝ => 3*x^50) 0 by fun_prop).eventually_lt
        continuousAt_const (by norm_num)).and
        ((show ContinuousAt (fun x : ℝ => x*G) 0 by fun_prop).eventually_lt
          continuousAt_const (by norm_num)))
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε he h
  change 0 < ε at he
  refine ⟨(lt_min_iff.mp h.1).1.le,(lt_min_iff.mp h.1).2.le,h.2.1.le,?_⟩
  intro ψ mem x hx
  have hψ := mem.smooth
  let a := fun x => ∑ j : Axis, |t x * PressureRows.D (dy j) ψ x|
  have hval : |ψ x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact bound ψ mem x hx [] (by decide)
  have hside (j : Axis) : |t x * PressureRows.D (dy j) ψ x| ≤ S*C := by
    rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    have hD : ‖PressureRows.D (dy j) ψ x‖ ≤ C :=
      bound ψ mem x hx [sideIndex j] (by simp)
    exact mul_le_mul (hS x hx) hD (norm_nonneg _) ((norm_nonneg _).trans (hS x hx))
  have hG : |ψ x| + a x ≤ G := by
    unfold a G
    rw [Fin.sum_univ_two]
    exact add_le_add hval (add_le_add (hside 0) (hside 1))
  have hall : ε*(|ψ x| + a x) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left hG he.le).trans h.2.2.le
  rw [mul_add] at hall
  have ha : 0 ≤ a x := Finset.sum_nonneg fun j _ => abs_nonneg _
  constructor
  · have hm : |ε*ψ x| = ε*|ψ x| := by rw [abs_mul,abs_of_pos he]
    unfold lowerLapse
    linarith only [hall,hm,neg_le_abs (ε*ψ x),mul_nonneg he.le ha]
  · have eq : (∑ j, |lowerClockSlope t (lowerLapse ψ ε) x j|) = ε*a x := by
      unfold a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lowerClockSlope,lowerLapse_derivative ψ ε x _ (hψ.differentiable (by simp) x),
        mul_left_comm,abs_mul,abs_of_pos he]
    rw [eq]
    exact (le_add_of_nonneg_left (mul_nonneg he.le (abs_nonneg _))).trans hall

theorem center_profile (t : Point →L[ℝ] ℝ) {ψ : Point → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (d : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^4 ≤ r/2 ∧ ε^4 ≤ 1/2 ∧ 3*ε^50 ≤ 1 ∧
      ∀ x ∈ entryParent d, 1/2 ≤ lowerLapse ψ ε x ∧
        ∑ j, |lowerClockSlope t (lowerLapse ψ ε) x j| ≤ 1/4 := by
  filter_upwards [center_profile_family t (.fixed ψ hψ) d hr] with ε he
  exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2 ψ (ClockProfiles.fixed_mem ψ hψ)⟩

/-- The sole static coefficient test is on the fixed region K. In
particular it is not a condition on the solution at an unknown time. -/
theorem EntryData.centerTest {k : Cut} {B : Box} {i : Family} {e : Eigen}
    {K : Set Q} {ψ : Point → ℝ} {M L ε Δ d r S K₀ G G₀ L₀ H₀ c Λ ν₀ : ℝ}
    {hw : 0 < Δ*ε^2} {hs : 0 ≤ S}
    (h : k.EntryData (entryBox hw hs) B i ψ (Δ*ε^2) ε K₀ G)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : k.q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (plan : LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (width : Δ*ε^2 ≤ d)
    (hspeed : ∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4)
    (profile : ε^4 ≤ r/2 ∧ ε^4 ≤ 1/2 ∧ 3*ε^50 ≤ 1 ∧
      ∀ x ∈ entryParent d, 1/2 ≤ lowerLapse ψ ε x ∧
        ∑ j, |lowerClockSlope k.t (lowerLapse ψ ε) x j| ≤ 1/4)
    (initial : ∀ z ∈ Icc B.lo B.hi, let p := event B.start z
      dist (k.q.U p) MHD.rest ≤ r/2 ∧ ‖(state k.q p).2.1.2‖ ≤ 1/2) :
    k.CenterTest (entryBox hw hs) K ε M L := by
  obtain ⟨small,tilt,short,clock⟩ := profile
  have hg := profile_smooth h.lapse h.profile
  have hi (y : Point) : k.g (clockChange k.t dt k.g y) = k.g y := by
    simp only [clockChange,h.lapse,lowerLapse,htime]
  intro u hu b duration center spacing near s ht z hz
  let x := event s z
  let y : Cell (entryBox hw hs) := ⟨z,hz⟩
  let p := event B.start z
  obtain ⟨hr,hk⟩ := initial z (h.cell.subset y.property)
  have hnear : ‖k.normalizedTrace ε x - LowerMatrix.normalized ε (state k.q p)‖ ≤ ε^4 := by
    have hd := near s ht y
    rw [dist_eq_norm] at hd
    change ‖k.normalizedTrace ε x - LowerMatrix.normalized ε
      (state k.q (k.F (event (entryBox hw hs).start y)))‖ ≤ ε^4 at hd
    rw [h.entry_point y] at hd
    exact hd
  have speed := hspeed (k.q.U (k.F x)) (by
    have diff : dist (k.q.U (k.F x)) (k.q.U p) ≤ ε^4 := by
      rw [dist_eq_norm]
      exact (norm_fst_le _).trans hnear
    exact (dist_triangle _ (k.q.U p) _).trans
      ((add_le_add (diff.trans small) hr).trans_eq (add_halves r)))
  have slope (j : Axis) : |k.G.fields.K (k.F x) j| ≤ 1 := by
    have diff : ‖k.G.fields.K (k.F x) - (state k.q p).2.1.2‖ ≤ ε^4 :=
      (norm_snd_le _).trans ((norm_fst_le _).trans ((norm_snd_le _).trans hnear))
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans
      ((sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans diff)).trans
        ((add_le_add hk tilt).trans_eq (add_halves (1:ℝ))))
  have sm : ∀ᶠ v in 𝓝 x, Smooth k.q (k.F v) :=
    h.chart s (Icc_subset_Icc_right hu.2 ht) z hz
  have loc : x ∈ entryParent d := entryBox_on_parent hw hu.1 width (duration.trans short) s ht z hz
  have bounds := clock x loc
  rw [← h.lapse] at bounds
  have hn : k.g x ≠ 0 := ((by norm_num : (0:ℝ) < 1/2).trans_le bounds.1).ne'
  have inv := (hg.continuous.continuousAt.eventually_ne hn).mono fun y hy => And.intro hy (hi y)
  have side (j : Axis) := speed j.succ
  exact ⟨⟨e,K,heq,hTest,center s ht z hz⟩,he,h.time,sm.mono fun _ hy => hy.valid,inv,
    (material_packed_near hg sm).self_of_nhds,spacing s ht z hz,side,
    fun j => (actual_clock_d_bound k.q (k.F x) sm.self_of_nhds.valid j).trans (side j),
    bounds.2,material_multiplier (k := k) (x := x) sm.self_of_nhds he he₁
      ((speed 0).trans (by norm_num)) side slope plan hν hcut⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.centerTest
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.center_profile_family
