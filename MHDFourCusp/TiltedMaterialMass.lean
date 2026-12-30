import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedMaterialEntrance
import MHDFourCusp.TiltedNormalizedLowWindow

/-!
# Supply the material jets from the uncut energy

The low window and physical drift use the very same minimum and
uncut mass, not pointwise assumptions on commutators. A separate
two-jet allowance from the entrance does not depend on the energy
constant. Only the parts of the spatial test segments outside the
box need collar data.

The theorem below fixes b before choosing the Sobolev constants. It
does not assert uniformity as the longitudinal interval shrinks.
-/
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology MeasureTheory
open LowerMaterial
open PressureEnergy (Box event)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable {k : Cut} {b : Box} {x y : Point} {ε : ℝ}

theorem entry_event {s a : ℝ} {z : PressureEnergy.Space}
    (ht : k.t dt = 1) (hz : k.t (event a z) = 0) :
    k.entry (event s z) = event a z := by
  have h : event s z = event a z + (s-a) • dt := by
    change s • dt + Cartesian.spatial 2 z = a • dt + Cartesian.spatial 2 z + (s-a) • dt
    rw [add_right_comm,← add_smul,add_sub_cancel]
  rw [entry,h,map_add,map_smul,hz,ht,smul_eq_mul,mul_one,zero_add,
    add_assoc,← add_smul,add_neg_cancel,zero_smul,add_zero]

/-- One inverse amplitude, and no inverse spacing, is lost when
passing to the normalized state. -/
theorem normalized_jet_drift (he : 0 < ε) (he₁ : ε ≤ 1)
    (hx : ContDiffAt ℝ ∞ (state k.q ∘ k.F) x)
    (hy : ContDiffAt ℝ ∞ (state k.q ∘ k.F) y)
    (β : Word) (hd : ‖jet β (state k.q ∘ k.F) x - jet β (state k.q ∘ k.F) y‖ ≤ ε^5) :
    ‖jet β (k.normalizedTrace ε) x - jet β (k.normalizedTrace ε) y‖ ≤ ε^4 := by
  let f := state k.q ∘ k.F
  let L := ε⁻¹ • inputUnits ε
  have eq : k.normalizedTrace ε = fun z => L (f z) :=
    funext fun z => normalized_inputUnits ε he.ne' (f z)
  let w := jet β f x - jet β f y
  have hw : ‖inputUnits ε w‖ ≤ ‖w‖ := by
    refine (inputUnits_norm ε he.le he₁ w).trans ?_
    simp only [SmallDensity.scaled,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have hn : 0 ≤ max |w.2.1.1| ‖w.2.1.2‖ := (abs_nonneg _).trans (le_max_left _ _)
    exact max_le_max le_rfl (max_le_max (mul_le_of_le_one_left hn he₁) le_rfl)
  rw [eq,jet_linear hx L,jet_linear hy L,← map_sub]
  change ‖ε⁻¹ • inputUnits ε w‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he]
  exact (hw.trans hd).trans_eq (by ring)

theorem pressure_jets_of_mass (b : Box) (hwidth : b.lo 0 < b.hi 0)
    (E H c₀ V B : ℝ) (hE : 0 ≤ E) (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hB : 0 ≤ B) :
    ∃ U ≥ V+1, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (k : Cut) (w : RowBounds) (c ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      ε ≤ 1 → c₀*ε ≤ c → 16 ≤ k.N → U ≤ w.low →
      k.t dt = 1 → (∀ z : Cell b, k.t (event b.start z) = 0) →
      ContDiff ℝ ∞ k.g → m b.start ≤ H*ε^50 → Time.Clock m b.start b.stop c →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) →
      b.On (fun x => k.q.J (k.F x) ≤ 1) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity k.q k.F ε k.N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
          (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B) →
      k.ExteriorJets b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  obtain ⟨U,_,hU⟩ := cut_normalized_low_window_of_mass_and_entrance
    b hwidth E H c₀ B hE hH hc₀ hB
  obtain ⟨C,hC,hcut⟩ := lowWord_drift_from_tilted_energy b hwidth
  refine ⟨max (V+1) U,le_max_left _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin,hU,tilted_drift_entry_scale hE hC hH hc₀]
    with ε he hlow hscale
  change 0 < ε at he
  intro k w c ρ m he₁ hc hN hw ht hzero hg hm₀ hclock hs hj hmass hr hv hi hcollar
  have ha := left_mem_Icc.mpr b.time
  let f := state k.q ∘ k.F
  have near (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) :
      ∀ᶠ y in 𝓝 (event s z), ContDiffAt ℝ ∞ f y :=
    material_packed_near hg (hs s h z z.property)
  have hopen (s) (h : s ∈ Icc b.start b.stop) :
      ∃ W : Set Point, IsOpen W ∧ (∀ z : Cell b, event s z ∈ W) ∧ ContDiffOn ℝ ∞ f W := by
    refine ⟨_root_.interior {y | ContDiffAt ℝ ∞ f y},isOpen_interior,
      fun z => mem_interior_iff_mem_nhds.mpr (near s h z),?_⟩
    intro y hy
    exact (show ContDiffAt ℝ ∞ f y from interior_subset (s := {y | ContDiffAt ℝ ∞ f y}) hy).contDiffWithinAt
  have upper (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) := hj s h z z.property
  have low := hlow k.q k.F c k.N he₁ hc hN hm₀ hclock upper hopen hmass hi
  have drift (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) (β : Word) (hβ : β.length ≤ 13) :
      ‖jet β f (event s z) - jet β f (event b.start z)‖ ≤ ε^5 := by
    have hd := hcut k.q k.F ε E c k.N he he₁ hE hN hclock upper hopen hmass s h z β hβ
    refine (hd.trans ?_).trans (hscale (m b.start) c (hclock.pos _ ha).le hm₀ hc)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
      (div_nonneg (by positivity) (mul_pos hclock.rate he).le)
  have driftN (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) (β : Word) (hβ : β.length ≤ 2) :=
    normalized_jet_drift (k := k) he he₁ (near s h z).self_of_nhds
      (near b.start ha z).self_of_nhds β (drift s h z β (by omega))
  have two (s) (h : s ∈ Icc b.start b.stop) (z : Cell b) (β : Word) (hβ : β.length ≤ 2) :
      ‖jet β (k.normalizedTrace ε) (event s z)‖ ≤ V+1 := by
    have hh := (driftN s h z β hβ).trans (pow_le_one₀ he.le he₁)
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hh)).trans
      (add_le_add (hv z β hβ) le_rfl)
  constructor
  · intro s h z hz β hβ
    rw [entry_event (s := s) ht (hzero ⟨z,hz⟩)]
    exact drift s h ⟨z,hz⟩ β (by omega)
  intro s h z hz
  let u : Cell b := ⟨z,hz⟩
  have hm : m s ≤ k.q.J (k.F (event s u)) := by
    have hb : BddBelow (range (cutLevel b (k.q.J ∘ k.F) s)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨v,rfl⟩
      exact (hs s h v v.property).self_of_nhds.valid.positive.le
    exact csInf_le hb ⟨u,rfl⟩
  change k.PressureJets w (event s z) (m (event s z none)) ε (V+1) ρ
  rw [event_none]
  refine ⟨hs s h z hz,hr u (Metric.mem_closedBall.mpr ?_),hclock.pos s h,hm,hj s h z hz,
    fun i => two s h u [i] (by simp),?_,?_⟩
  · rw [dist_eq_norm]
    exact driftN s h u [] (by simp)
  · right
    intro i hi' a ha'
    let y := spacingSegment (event s u) i (k.q.J (k.F (event s u))) ρ a
    by_cases hy : ∃ v : Cell b, y = event s v
    · obtain ⟨v,hv'⟩ := hy
      change Smooth k.q (k.F y) ∧ ‖jet [i,i] (k.normalizedTrace ε) y‖ ≤ V+1
      rw [hv']
      exact ⟨(hs s h v v.property).self_of_nhds,two s h v [i,i] (by simp)⟩
    · exact hcollar s h u i hi' a ha' hy
  · intro β _ hβ
    exact (low s h u β hβ).trans ((le_max_right _ _).trans hw)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.pressure_jets_of_mass
