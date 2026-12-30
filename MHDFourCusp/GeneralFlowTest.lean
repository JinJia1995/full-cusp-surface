import MHDFourCusp.TiltedJointPhysicalCenter
import MHDFourCusp.GeneralFlowMaterial

/-!
# Speed and inclination test throughout the compact segment
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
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
theorem EntryData.centerTest_fields {k : Cut} {B : Box} {i : Family} {e : Eigen}
    {K : Set Q} {ψ : Point → ℝ} {M L ε Δ d r S K₀ G G₀ L₀ H₀ c Λ ν₀ : ℝ}
    {hw : 0 < Δ*ε^2} {hs : 0 ≤ S}
    (h : k.EntryData (entryBox hw hs) B i ψ (Δ*ε^2) ε K₀ G)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : k.q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (plan : LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (width : Δ*ε^2 ≤ d)
    (hspeed : ∀ u : State, fieldDistance u ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4)
    (profile : ε^4 ≤ r/2 ∧ ε^4 ≤ 1/2 ∧ 3*ε^50 ≤ 1 ∧
      ∀ x ∈ entryParent d, 1/2 ≤ lowerLapse ψ ε x ∧
        ∑ j, |lowerClockSlope k.t (lowerLapse ψ ε) x j| ≤ 1/4)
    (initial : ∀ z ∈ Icc B.lo B.hi, let p := event B.start z
      fieldDistance (k.q.U p) ≤ r/2 ∧ ‖(state k.q p).2.1.2‖ ≤ 1/2) :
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
    exact (field_triangle _ (k.q.U p)).trans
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
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.centerTest_fields
