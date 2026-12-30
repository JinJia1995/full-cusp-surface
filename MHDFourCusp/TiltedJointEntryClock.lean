import MHDFourCusp.TiltedJointBootstrap
import MHDFourCusp.TiltedMaterialMass
import MHDFourCusp.HighRate

/-!
# The minimum and the signed rate on the incoming pressure cell

Translate the already constructed physical face to the zero slice of the
affine clock. On this slice the pressure labels agree exactly, but the
time derivative acquires a lapse. The minimum is always the minimum of
the *pulled* spacing. Only its scalar time jet is needed for the clock.
-/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Box event vec)
open PressureRows (D HasD)
open Divergence (dt)
open Recovery.Product (pulledStateJet pulledScaledDensity)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open scoped ContDiff

/-- The incoming rate and the cap both come from the same physical face.
`ReadyFace.transfer` permits using the chart of a matched extension. -/
structure EntryData (k : Cut) (b B : Box) (i : Family) (ψ : Point → ℝ)
    (δ ε K G : ℝ) : Prop where
  face : ReadyFace i B k.q δ ε K
  cell : Icc b.lo b.hi = Icc B.lo B.hi
  origin : k.d₀ = (B.start - b.start) • dt
  time : k.t dt = 1
  zero : ∀ z : Cell b, k.t (event b.start z) = 0
  lapse : k.g = lowerLapse ψ ε
  profile : ContDiff ℝ ∞ ψ
  fixed : ∀ x, D dt ψ x = 0
  bound : ∀ z : Cell b, |ψ (event b.start z)| ≤ G
  chart : b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y))

variable {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ} {δ ε K G : ℝ}

private def spacingProject : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)

private theorem spacing_jet {x : Point} (hs : ContDiffAt ℝ ∞ (state k.q ∘ k.F) x)
    (β : Word) :
    jet β (k.q.J ∘ k.F) x = (pulledStateJet k.q k.F β x).2.1.1 :=
  jet_linear hs spacingProject β

private theorem spacing_le (w : Q) : |w.2.1.1| ≤ ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))

private theorem short_duration {a u s : ℝ} {m : ℝ → ℝ}
    (hc : Time.Clock m a u (clockFactor i*ε)) (he : 0 < ε)
    (hstart : m a ≤ (51/50)*i.k*ε^51) (hs : s ∈ Icc a u) :
    s-a ≤ 2*ε^50 := by
  have hcap : m a ≤ ((51/50)*i.k*ε)*ε^50 := hstart.trans_eq (by ring)
  have hk := i.k_pos
  refine (clock_duration hc (clockFactor_pos i) he hcap hs).trans ?_
  calc
    _ = ((51/50)/(997/1000):ℝ)*ε^50 := by unfold clockFactor; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg he.le _)

namespace EntryData
variable (h : k.EntryData b B i ψ δ ε K G)
include h

theorem entry_point (z : Cell b) :
    k.F (event b.start z) = event B.start z := by
  rw [F,affineClock,PressureRows.clockChange,h.zero z,zero_mul,zero_smul,add_zero,h.origin]
  change b.start • dt + Cartesian.spatial 2 z + (B.start-b.start) • dt =
    B.start • dt + Cartesian.spatial 2 z
  rw [add_right_comm,← add_smul,add_sub_cancel]

theorem initial_cap_sharp :
    cutMinimum b (k.q.J ∘ k.F) b.start ≤ (51/50)*i.k*ε^51 := by
  have eq : range (cutLevel b (k.q.J ∘ k.F) b.start) = range (level B k.q B.start) := by
    ext r
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨⟨z,h.cell ▸ z.property⟩,?_⟩
      change k.q.J (event B.start z) = k.q.J (k.F (event b.start z))
      rw [h.entry_point]
    · rintro ⟨z,rfl⟩
      let w : Cell b := ⟨z,h.cell.symm ▸ z.property⟩
      refine ⟨w,?_⟩
      change k.q.J (k.F (event b.start w)) = k.q.J (event B.start w)
      rw [h.entry_point]
  rw [cutMinimum,eq]
  exact h.face.low

theorem initial_cap (he : 0 < ε) (he₁ : ε ≤ 1) :
    cutMinimum b (k.q.J ∘ k.F) b.start ≤ (51/50)*i.k*ε^50 :=
  h.initial_cap_sharp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one he.le he₁ (by decide)) (mul_nonneg (by norm_num) i.k_pos.le))

/-- Retain the extra power on the physical incoming face to supply
the short-time input of the material construction. -/
theorem short_window (he : 0 < ε)
    (hc : Time.Clock (cutMinimum b (k.q.J ∘ k.F)) b.start b.stop (clockFactor i*ε)) :
    b.On (fun x => |k.t x| ≤ 2*ε^50) := by
  intro s hs z hz
  have hx : event s z = event b.start z + (s-b.start) • dt := by
    change s • dt + Cartesian.spatial 2 z = b.start • dt + Cartesian.spatial 2 z + (s-b.start) • dt
    rw [add_right_comm,← add_smul,add_sub_cancel]
  change |k.t (event s z)| ≤ 2*ε^50
  rw [hx,map_add,h.zero ⟨z,hz⟩,map_smul,h.time,smul_eq_mul,mul_one,zero_add,
    abs_of_nonneg (sub_nonneg.mpr hs.1)]
  exact short_duration hc he h.initial_cap_sharp hs

theorem entry_rate (he : 0 < ε) (he₁ : ε ≤ 1) (z : Cell b) :
    |D dt (k.q.J ∘ k.F) (event b.start z) + ε*i.k| ≤ ((1+G)*K + G*i.k)*ε^2 := by
  let x := event b.start z
  have hg := (profile_smooth h.lapse h.profile).differentiable (by simp) x
  have h₀ : D dt k.g x = 0 := by
    rw [h.lapse,lowerLapse_derivative ψ ε x dt (h.profile.differentiable (by simp) x),
      h.fixed,mul_zero]
  have hF : HasD x dt k.F (k.g x • dt) := by
    simpa only [F,affineClock,add_zero] using
      (PressureRows.clockChange_time k.t dt k.g x hg h.time h₀).add (HasD.const x dt k.d₀)
  have hv : k.q.Valid (k.F x) := (h.chart _ (left_mem_Icc.mpr b.time) z z.property).self_of_nhds.valid
  have hd := (HasD.eval (hv.J_D dt).diff (k.g x • dt)).comp
    (z := x) (a := dt) (f := k.F) hF
  have hx : D dt (k.q.J ∘ k.F) x = k.g x * D dt k.q.J (k.F x) := by
    simpa only [D,map_smul,smul_eq_mul] using hd.value
  have rate : |D dt k.q.J (k.F x) + ε*i.k| ≤ K*ε^2 := by
    rw [show k.F x = event B.start z from h.entry_point z]
    exact h.face.derivative z (h.cell ▸ z.property)
  rw [hx,congrFun h.lapse x]
  exact tilted_entry_rate he he₁ (h.bound z) rate

private theorem packed_near (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : Cell b) :
    ∀ᶠ y in 𝓝 (event s z), ContDiffAt ℝ ∞ (state k.q ∘ k.F) y :=
  material_packed_near (profile_smooth h.lapse h.profile) (h.chart s hs z z.property)

/-- The left extension is supplied by local smoothness and compactness
of the initial slice; no time extension of the solution is assumed. -/
theorem spacing_slab (he : 0 < ε) (he₁ : ε ≤ 1) :
    let m := cutMinimum b (k.q.J ∘ k.F)
    ∃ J V : ℝ → Cell b → ℝ, Spacing.Slab J V m b.start b.stop ∧
      (∀ s ∈ Icc b.start b.stop, ∀ z, J s z = k.q.J (k.F (event s z)) ∧
        V s z = D dt (k.q.J ∘ k.F) (event s z)) ∧
      m b.start ≤ 1 ∧ (∀ s ∈ Icc b.start b.stop, ∀ z, 0 < J s z) ∧
      ∀ z, |V b.start z + ε*i.k| ≤ ((1+G)*K + G*i.k)*ε^2 := by
  intro m
  let j := k.q.J ∘ k.F
  have hs (s : ℝ) (hu : s ∈ Icc b.start b.stop) (z : Cell b) :
      ContDiffAt ℝ 1 j (event s z) :=
    (h.packed_near s hu z).self_of_nhds.snd.fst.fst.of_le (by simp)
  have ha := left_mem_Icc.mpr b.time
  have hn : ∀ᶠ s in 𝓝 b.start, ∀ z ∈ Icc b.lo b.hi, ContDiffAt ℝ 1 j (event s z) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z hz
    exact (Box.event_cont.tendsto _).eventually ((hs _ ha ⟨z,hz⟩).eventually (by simp))
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  have hc (s : ℝ) (hu : s ∈ Icc (b.start-r) b.stop) (z : Cell b) :
      ContDiffAt ℝ 1 j (event s z) := by
    by_cases ht : b.start ≤ s
    · exact hs _ ⟨ht,hu.2⟩ z
    apply hh _ z z.property
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [hu.1],by linarith only [ht,hr]⟩
  obtain ⟨J,V,slab,eq⟩ := cutSpacingSlab b j (sub_lt_self _ hr) hc
  refine ⟨J,V,slab,eq,?_,?_,?_⟩
  · let z : Cell b := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
    refine ((slab.least _ ha).2 ⟨z,rfl⟩).trans ?_
    rw [(eq _ ha z).1]
    change k.q.J (k.F (event b.start z)) ≤ 1
    rw [h.entry_point]
    exact h.face.upper z (h.cell ▸ z.property)
  · intro s hu z
    rw [(eq s hu z).1]
    exact (h.chart s hu z z.property).self_of_nhds.valid.positive
  · intro z
    rw [(eq _ ha z).2]
    exact h.entry_rate he he₁ z

/-- A direct route when the full first-jet estimate is already available. -/
theorem entry_clock (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hd : b.On (fun x => k.FirstDrift x ε)) :
    let m := cutMinimum b (k.q.J ∘ k.F)
    Time.Clock m b.start b.stop (clockFactor i*ε) ∧
    ∀ s ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici s) s →
      ∀ z ∈ Icc b.lo b.hi, k.compression (event s z) / k.q.J (k.F (event s z)) ≤
        (101/100)*(-v/m s) := by
  intro m
  obtain ⟨J,V,slab,eq,hi,hp,hr⟩ := h.spacing_slab he he₁
  have ha := left_mem_Icc.mpr b.time
  have drift (s) (hs : s ∈ Ico b.start b.stop) (z : Cell b) :
      |V s z - V b.start z| ≤ ε^5 := by
    have hu := Ico_subset_Icc_self hs
    have ht := hd s hu z z.property [none] (by simp)
    rw [entry_event (s := s) h.time (h.zero z)] at ht
    rw [(eq s hu z).2,(eq _ ha z).2]
    change |jet [none] (k.q.J ∘ k.F) (event s z) - jet [none] (k.q.J ∘ k.F) (event b.start z)| ≤ _
    rw [spacing_jet (h.packed_near s hu z).self_of_nhds,
      spacing_jet (h.packed_near _ ha z).self_of_nhds]
    exact (spacing_le (pulledStateJet k.q k.F [none] (event s z) -
      pulledStateJet k.q k.F [none] (event b.start z))).trans ht
  obtain ⟨hc,hsign⟩ := clock_from_entry slab b.time he hsmall hi hp hr drift
  refine ⟨hc,?_⟩
  intro s hs v hv z hz
  have ht := hsign s hs v hv ⟨z,hz⟩
  rw [(eq s (Ico_subset_Icc_self hs) _).1,(eq s (Ico_subset_Icc_self hs) _).2] at ht
  exact ht

end EntryData

/-- A bound for the second time component suffices without assuming
any first-jet drift. This is the zero-energy specialization of the joint
first-contact argument; only the spacing barrier is active. -/
private theorem clock_from_acceleration {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J V : ℝ → X → ℝ} {m : ℝ → ℝ} {a u R U : ℝ}
    (slab : Spacing.Slab J V m a u) (ha : a ≤ u) (he : 0 < ε) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hsmall : K*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hdsmall : (2*U/clockFactor i)*Real.sqrt R*ε^23 ≤ ε^5/2)
    (hi : m a ≤ 1) (hstart : m a ≤ R*ε^50)
    (hp : ∀ s ∈ Icc a u, ∀ z, 0 < J s z)
    (hr : ∀ z, |V a z + ε*i.k| ≤ K*ε^2)
    (hacc : ∀ s ∈ Ico a u, ∀ z, ∃ w, HasDerivWithinAt (fun t => V t z) w (Ici s) s ∧
      |w| ≤ U/ε*m s^(-(1:ℝ)/2)) :
    Time.Clock m a u (clockFactor i*ε) ∧
      ∀ s ∈ Ico a u, ∀ v, HasDerivWithinAt m v (Ici s) s →
        ∀ z, -V s z / J s z ≤ (101/100)*(-v/m s) := by
  have hb := close_joint (F := fun _ => 0) (W := fun _ => 0)
    (L := 0) (Λ := 0) (B := 1) (G₉ := 0) (G₄ := 0) (G₁ := 0)
    slab ha he hR zero_lt_one hU hsmall hdsmall (by norm_num) hi hstart hp hr
    continuousOn_const continuousOn_const (fun _ _ => ⟨le_rfl,le_rfl⟩) zero_le_one
    le_rfl le_rfl le_rfl (by simpa [exponentBound] using Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    le_rfl (by simp) (by
      intro t ht _ _ _ s hs
      exact ⟨hacc s ⟨hs.1,hs.2.trans_le ht.2⟩,0,hasDerivWithinAt_const _ _ _,by simp⟩)
  exact ⟨hb.1,hb.2.1⟩

private theorem acceleration_price {m U Y v : ℝ} (hm : 0 < m) (he : 0 < ε)
    (hv : |v| ≤ Y) (hy : Real.sqrt m * (ε*Y) ≤ U) :
    |v| ≤ U/ε*m^(-(1:ℝ)/2) := by
  rw [neg_div,Real.rpow_neg hm.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  apply hv.trans
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hm),le_div_iff₀ he]
  exact le_trans (le_of_eq (by ring)) hy

def UncutMass (k : Cut) (b : Box) (ε m s E : ℝ) : Prop :=
  let d := fun z : Cell b => pulledScaledDensity k.q k.F ε k.N m (event s z)
  Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
    (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E

/-- The Sobolev constant is chosen on the fixed spatial cell. Only the
single slice being tested needs a mass bound. In particular this can
also be used inside `close_joint` on a trial prefix. -/
theorem acceleration_of_mass (b : Box) (hwidth : b.lo 0 < b.hi 0) (E : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ {k : Cut} {ε m s : ℝ} {V : ℝ → Cell b → ℝ},
      0 < ε → ε ≤ 1 → 16 ≤ k.N → s ∈ Ico b.start b.stop → 0 < m →
      (∀ t ∈ Icc b.start b.stop, ∀ z, V t z = D dt (k.q.J ∘ k.F) (event t z)) →
      (∀ z : Cell b, ∀ᶠ y in 𝓝 (event s z), ContDiffAt ℝ ∞ (state k.q ∘ k.F) y) →
      (∀ z : Cell b, m ≤ k.q.J (k.F (event s z))) →
      (∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1) →
      k.UncutMass b ε m s E →
      ∀ z, ∃ w, HasDerivWithinAt (fun t => V t z) w (Ici s) s ∧
        |w| ≤ U/ε*m^(-(1:ℝ)/2) := by
  obtain ⟨C,hC,hcut⟩ := cut_low_word_from_scaled_energy b hwidth
  refine ⟨C*Real.sqrt E,by positivity,?_⟩
  intro k ε m s V he he₁ hN hs hm hv hn hl hu hmass z
  let f := state k.q ∘ k.F
  let j := k.q.J ∘ k.F
  let W := _root_.interior {y | ContDiffAt ℝ ∞ f y}
  have hw (y : Cell b) : event s y ∈ W := mem_interior_iff_mem_nhds.mpr (hn y)
  have hf : ContDiffOn ℝ ∞ f W := fun y hy =>
    (show ContDiffAt ℝ ∞ f y from interior_subset hy).contDiffWithinAt
  have hjet := hcut k.q k.F s m ε k.N W [none,none] hm hN (by simp) (by simp)
    hl hu isOpen_interior hw hf hmass.1 z
  have hj : ContDiffAt ℝ ∞ j (event s z) := (hn z).self_of_nhds.snd.fst.fst
  have hevent : HasDerivAt (fun t => event t z) dt s := by
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
  have hd₀ := ((step_smooth hj none).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => event t z) s hevent
  have hd : HasDerivAt (fun t => D dt j (event t z))
      (jet [none,none] j (event s z)) s := hd₀
  refine ⟨_,hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ left_mem_Ici,?_⟩
  · filter_upwards [Ico_mem_nhdsGE hs.2] with t ht
    exact hv t ⟨hs.1.trans ht.1,ht.2.le⟩ z
  · have hx := (hn z).self_of_nhds
    let w := pulledStateJet k.q k.F [none,none] (event s z)
    have hv' : |jet [none,none] j (event s z)| ≤ ‖w‖ := by
      unfold j
      rw [spacing_jet hx]
      exact spacing_le w
    exact acceleration_price hm he hv' ((mul_le_mul_of_nonneg_left
      (lowCutScale_norm_lower he he₁ w) (Real.sqrt_nonneg m)).trans
        (hjet.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass.2) hC)))

/-- One amplitude margin suffices for every order and chart on this
fixed spatial cell with the indicated mass budget. There is no
hypothesis on the pulled first-jet drift, the minimum or its rate. -/
theorem entry_clock_of_mass (b : Box) (hwidth : b.lo 0 < b.hi 0) (E K G : ℝ) :
    ∃ r > (0:ℝ), ∀ ε, 0 < ε → ε ≤ r →
    ∀ {k : Cut} {B : Box} {i : Family} {ψ : Point → ℝ} {δ : ℝ},
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.EntryData b B i ψ δ ε K G → 16 ≤ k.N →
      b.On (fun x => k.q.J (k.F x) ≤ 1) →
      (∀ s ∈ Ico b.start b.stop, k.UncutMass b ε (m s) s E) →
      m b.start ≤ (51/50)*i.k*ε^50 ∧ Time.Clock m b.start b.stop (clockFactor i*ε) ∧
      ∀ s ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici s) s →
        ∀ z ∈ Icc b.lo b.hi, k.compression (event s z) / k.q.J (k.F (event s z)) ≤
          (101/100)*(-v/m s) + ε/(4*(k.N:ℝ)*m s) := by
  obtain ⟨U,hU,hacc⟩ := acceleration_of_mass b hwidth E
  let R := fun i : Family => (51/50:ℝ)*i.k
  obtain ⟨r,hr,hr₁,hsmall⟩ := four_clock_margin (fun i => (1+G)*K + G*i.k)
  obtain ⟨d,hd,_,hres⟩ := four_reserves R (fun _ => U) (fun _ => 0) (fun _ => 1)
    (fun _ => zero_lt_one)
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro ε he hε k B i ψ δ m h hN hu hmass
  have he₁ := (le_min_iff.mp hε).1.trans hr₁
  have hcap : m b.start ≤ R i*ε^50 := h.initial_cap he he₁
  have hR : 0 ≤ R i := mul_nonneg (by norm_num) i.k_pos.le
  obtain ⟨J,V,slab,eq,hi,hp,hrate⟩ := h.spacing_slab he he₁
  have hder (s) (hs : s ∈ Ico b.start b.stop) (z : Cell b) :
      ∃ w, HasDerivWithinAt (fun t => V t z) w (Ici s) s ∧
        |w| ≤ U/ε*m s^(-(1:ℝ)/2) := by
    have ht := Ico_subset_Icc_self hs
    have hmin := slab.least s ht
    obtain ⟨y,hy⟩ := hmin.1
    have hm : 0 < m s := (hp s ht y).trans_eq hy
    exact hacc he he₁ hN hs hm (fun t hv y => (eq t hv y).2)
      (h.packed_near s ht) (fun y => (hmin.2 ⟨y,rfl⟩).trans_eq (eq s ht y).1)
      (fun y => hu s ht y y.property) (hmass s hs) z
  obtain ⟨hc,hsign⟩ := clock_from_acceleration slab b.time he hR hU
    (hsmall ε he (le_min_iff.mp hε).1 i) (hres ε he (le_min_iff.mp hε).2 i).1
    hi hcap hp hrate hder
  refine ⟨hcap,hc,?_⟩
  intro s hs v hv z hz
  have ht := hsign s hs v hv ⟨z,hz⟩
  rw [(eq s (Ico_subset_Icc_self hs) _).1,(eq s (Ico_subset_Icc_self hs) _).2] at ht
  have hm : 0 < m s := hc.pos s (Ico_subset_Icc_self hs)
  exact ht.trans (le_add_of_nonneg_right (div_nonneg he.le (by positivity)))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
