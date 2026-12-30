import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedJointEntryClock
import MHDFourCusp.TiltedJointRegular
import MHDFourCusp.TiltedMassRegularity
import MHDFourCusp.TiltedLowWordDrift
import MHDFourCusp.TiltedMaterialShrinkBox

/-!
# Removing the cutoff on a trial prefix

In the core the full packed density is paid for by the tested energy.
On the transition region the spacing may be as small as η ε⁴.  Only the
top transverse square has an inverse spacing, and its own word weight
pays that loss before integration.  The resulting price is independent
of both the amplitude and the location of the moving faces.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory Filter Topology
open PressureEnergy (Box event)
open Recovery.Product
open scoped ContDiff

private theorem uncut_two_sq {X : Type*} [NormedAddCommGroup X]
    {w : Fin 2 → X} {B : ℝ} (hw : ‖w‖ ≤ B) :
    Equivalence.sq w ≤ 2*B^2 := by
  have h (i : Fin 2) : ‖w i‖^2 ≤ B^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans hw) 2
  rw [Equivalence.sq,Fin.sum_univ_two,two_mul]
  exact add_le_add (h 0) (h 1)

private theorem weighted_collar_word {X : Type*} [NormedAddCommGroup X]
    {w : Frame.Q (Fin 2) X} {p J H η ε m r B : ℝ} {N n : ℕ}
    (he : ε ∈ Ioc 0 1) (hm : m ∈ Ioc 0 1) (hH : 0 ≤ H) (hη : 0 < η)
    (hcap : m ≤ H*ε^50) (hJ : η*ε^4 ≤ J) (hJ₁ : J ≤ 1)
    (hr : 0 ≤ r) (htop : n = N → 1 ≤ r) (hw : ‖w‖ ≤ B) (hp : ‖p‖ ≤ B) :
    m^r * StripNorm.density N n J w p ≤ (8+2*(H/η))*B^2 := by
  have hpos := (mul_pos hη (pow_pos he.1 4)).trans_le hJ
  have hU : ‖w.1‖ ≤ B := (le_max_left _ _).trans hw
  have hRest : ‖w.2‖ ≤ B := (le_max_right _ _).trans hw
  have hGeom : ‖w.2.1‖ ≤ B := (le_max_left _ _).trans hRest
  have hRes : ‖w.2.2‖ ≤ B := (le_max_right _ _).trans hRest
  have hD : ‖w.2.1.1‖ ≤ B := (le_max_left _ _).trans hGeom
  have hK : ‖w.2.1.2‖ ≤ B := (le_max_right _ _).trans hGeom
  have hV : ‖w.2.2.1‖ ≤ B := (le_max_left _ _).trans hRes
  have hW : ‖w.2.2.2‖ ≤ B := (le_max_right _ _).trans hRes
  have hbase : StripNorm.base w p ≤ 5*B^2 := by
    have hP := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hS := pow_le_pow_left₀ (norm_nonneg _) hD 2
    rw [Real.norm_eq_abs,sq_abs] at hP hS
    unfold StripNorm.base
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hU 2,hP,hS,uncut_two_sq hK]
  have hstate : StripNorm.state w ≤ 3*B^2 := by
    unfold StripNorm.state
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hV 2,uncut_two_sq hW]
  have hplain : m^r*(StripNorm.base w p + J*StripNorm.state w) ≤ 8*B^2 := by
    have hw₁ : m^r ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hm.1 hm.2 hr
    have hs := (mul_le_of_le_one_left (StripNorm.state_nonneg w) hJ₁).trans hstate
    refine (mul_le_of_le_one_left (add_nonneg (StripNorm.base_nonneg w p)
      (mul_nonneg hpos.le (StripNorm.state_nonneg w))) hw₁).trans ?_
    linarith only [hbase,hs]
  have hinv : m^r*(if n = N then Equivalence.sq w.2.1.2 / J else 0) ≤ (H/η)*(2*B^2) := by
    by_cases hn : n = N
    · have hm' : m^r ≤ m := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm.1 hm.2 (htop hn)
      have hsmall : m^r ≤ H*ε^4 := (hm'.trans hcap).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1.le he.2 (by decide : 4 ≤ 50)) hH)
      have hratio : m^r / J ≤ H / η := by
        apply (div_le_div_iff₀ hpos hη).mpr
        calc
          m^r * η ≤ H*ε^4 * η := mul_le_mul_of_nonneg_right hsmall hη.le
          _ = H * (η*ε^4) := by ring
          _ ≤ H * J := mul_le_mul_of_nonneg_left hJ hH
      rw [if_pos hn,← mul_div_assoc,mul_comm (m^r),mul_div_assoc,mul_comm]
      exact mul_le_mul hratio (uncut_two_sq hK) (Equivalence.sq_nonnegative _)
        (div_nonneg hH hη.le)
    · rw [if_neg hn,mul_zero]
      positivity
  rw [StripNorm.density,mul_add]
  exact (add_le_add hplain hinv).trans_eq (by ring)

private theorem uncut_cell_volume {a b A D : Strip.Point 2} (hsub : Icc a b ⊆ Icc A D) :
    (Cusp.Cell.cellVolume a b).real univ ≤ volume.real (Icc A D) := by
  rw [measureReal_def,Cusp.Cell.cellVolume,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,image_univ,Subtype.range_coe]
  exact ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono hsub)

def uncutPrice (N : ℕ) (M L E H η B : ℝ) (A D : PressureEnergy.Space) : ℝ :=
  cost M L*E + volume.real (Icc A D) *
    ((Hierarchy.positive N).card * ((8+2*(H/η))*B^2))

private theorem uncut_scaled {ε : ℝ} (he : ε ∈ Ioc 0 1) (w : Q) :
    ‖SmallDensity.scaled ε w‖ ≤ ‖w‖ := by
  have h : ‖ε • w.2.1‖ ≤ ‖w.2.1‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_of_le_one_left (norm_nonneg _) he.2
  change max ‖w.1‖ (max ‖ε • w.2.1‖ ‖w.2.2‖) ≤
    max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖)
  exact max_le_max le_rfl (max_le_max h le_rfl)

theorem uncut_orders {N : ℕ} (hN : 23 ≤ N) {α : Word} (hα : α ∈ Hierarchy.positive N) :
    0 < α.length ∧ α.length ≤ N := by
  rcases Finset.mem_union.mp hα with hl | ht
  · exact ⟨List.length_pos_iff.mpr (Finset.mem_erase.mp hl).1,(Hierarchy.below hl).le⟩
  · rw [StripNorm.mem_topWords.mp ht]
    exact ⟨by omega,le_rfl⟩

variable {k : Cut} {b : Box} {m : ℝ → ℝ} {ε M L c E H η B s : ℝ}
  {A D : PressureEnergy.Space}

/-- The position here is the jet of the pulled graph itself, the same
quantity used in the packed density. No order-zero bound is needed. -/
theorem uncut_collar_density {x : Point} {r : ℝ}
    (hN : 23 ≤ k.N) (he : ε ∈ Ioc 0 1) (hm : r ∈ Ioc 0 1)
    (hH : 0 ≤ H) (hη : 0 < η) (hcap : r ≤ H*ε^50)
    (hJ : η*ε^4 ≤ k.q.J (k.F x)) (hJ₁ : k.q.J (k.F x) ≤ 1)
    (hjets : ∀ α : Word, 0 < α.length → α.length ≤ k.N →
      ‖pulledStateJet k.q k.F α x‖ ≤ B ∧ ‖pulledPositionJet k.q k.F α x‖ ≤ B) :
    pulledScaledDensity k.q k.F ε k.N r x ≤
      (Hierarchy.positive k.N).card * ((8+2*(H/η))*B^2) := by
  classical
  unfold pulledScaledDensity
  calc
    _ ≤ ∑ _α ∈ Hierarchy.positive k.N, (8+2*(H/η))*B^2 := by
      apply Finset.sum_le_sum
      intro α hα
      obtain ⟨hl,hu⟩ := uncut_orders hN hα
      obtain ⟨hw,hp⟩ := hjets α hl hu
      have htop (ht : α.length = k.N) : 1 ≤ 2*power α := by
        have hlen : (23:ℝ) ≤ α.length := by exact_mod_cast hN.trans_eq ht.symm
        linarith only [hlen,degree_lo α,degree_weight α]
      exact weighted_collar_word he hm hH hη hcap hJ hJ₁
        (mul_nonneg (by norm_num) (power_nonneg α)) htop
        ((uncut_scaled he _).trans hw) hp
    _ = _ := by simp

/-- One trial cut is enough; neither the rate nor a bound on any later
cut is used. The core can have arbitrarily small positive spacing. -/
theorem Regular.uncut_slice (h : k.Regular b) (hs : s ∈ Icc b.start b.stop)
    (hp : ∀ z ∈ Icc b.lo b.hi, k.AtPoint ε M L (event s z))
    (hg : ∀ z ∈ Icc b.lo b.hi, k.Germs (event s z))
    (hsub : Icc b.lo b.hi ⊆ Icc A D) (hN : 23 ≤ k.N) (he₁ : ε ≤ 1)
    (hH : 0 ≤ H) (hη : 0 < η) (hm : m s ∈ Ioc 0 1) (hcap : m s ≤ H*ε^50)
    (htrial : k.energy b m s ≤ E)
    (hfloor : ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
      η*ε^4 ≤ k.q.J (k.F (event s z)))
    (hjets : ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
      ∀ α : Word, 0 < α.length → α.length ≤ k.N →
        ‖pulledStateJet k.q k.F α (event s z)‖ ≤ B ∧
        ‖pulledPositionJet k.q k.F α (event s z)‖ ≤ B) :
    k.UncutMass b ε (m s) s (uncutPrice k.N M L E H η B A D) := by
  obtain ⟨_,_,_,hT,_⟩ := (hp b.lo (left_mem_Icc.mpr b.sides)).test
  have hcost : 0 ≤ cost M L := zero_le_one.trans (cost_one hT.major hT.metric)
  have hF (z : Cell b) : ContDiffAt ℝ ∞ k.F (event s z) := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((k.t.contDiff.contDiffAt.mul
      ((hg z z.property).lapse.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  obtain ⟨hInt,hCut⟩ := affine_cut_density_integrable b k.q k.F s ε (m s) k.N hF
    (fun z => (hg z z.property).smooth)
  have hOn : IntegrableOn (fun z => b.weight z *
      pulledScaledDensity k.q k.F ε k.N (m s) (event s z)) (Icc b.lo b.hi) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr hCut
  have hpaid : b.mass (pulledScaledDensity k.q k.F ε k.N (m s)) s ≤
      b.mass (fun x => cost M L * k.density (m s) x) s := by
    apply setIntegral_mono_on hOn
      (((h.density_joint (m s)).const_mul (cost M L)).integrable hs) measurableSet_Icc
    intro z hz
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hraw : 0 ≤ pulledScaledDensity k.q k.F ε k.N (m s) (event s z) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm.1.le _)
        ((StripNorm.base_nonneg _ _).trans
          (StripNorm.base_le _ _ (hg z hz).smooth.valid.positive.le))
    have hpacked := (hp z hz).packed hm.1.le
    rw [pulledScaledSize,Real.sq_sqrt hraw] at hpacked
    exact hpacked
  rw [b.mass_const_mul,h.energy_eq m hs] at hpaid
  let C : ℝ := (Hierarchy.positive k.N).card * ((8+2*(H/η))*B^2)
  have hC : 0 ≤ C := by unfold C; positivity
  have huncut := cut_scaled_energy_without_cutoff b k.q k.F s ε (m s) C k.N hC hm.1
    (fun z => (hg z z.property).smooth.valid.positive.le) hInt hCut
    (fun z hz => uncut_collar_density hN ⟨(hp z z.property).positive,he₁⟩ hm
      hH hη hcap (hfloor z z.property hz) (hp z z.property).spacing (hjets z z.property hz))
  exact ⟨hInt,huncut.trans (add_le_add
    (hpaid.trans (mul_le_mul_of_nonneg_left htrial hcost))
    (mul_le_mul_of_nonneg_right (uncut_cell_volume hsub) hC))⟩

/-- The entrance cap propagates by the right derivative of the minimum,
without having to follow a choice of minimizer. -/
theorem Regular.uncut_of_trial (h : k.Regular b)
    (hp : b.On (k.AtPoint ε M L)) (hg : b.On k.Germs)
    (hc : Time.Clock m b.start b.stop c) (hsub : Icc b.lo b.hi ⊆ Icc A D)
    (hN : 23 ≤ k.N) (he₁ : ε ≤ 1) (hH : 0 ≤ H) (hη : 0 < η)
    (hm₀ : m b.start ≤ H*ε^50)
    (htrial : ∀ s ∈ Icc b.start b.stop, k.energy b m s ≤ E)
    (hfloor : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
      η*ε^4 ≤ k.q.J (k.F (event s z)))
    (hjets : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
      ∀ α : Word, 0 < α.length → α.length ≤ k.N →
        ‖pulledStateJet k.q k.F α (event s z)‖ ≤ B ∧
        ‖pulledPositionJet k.q k.F α (event s z)‖ ≤ B) :
    ∀ s ∈ Icc b.start b.stop,
      k.UncutMass b ε (m s) s (uncutPrice k.N M L E H η B A D) := by
  intro s hs
  have hmono : m s ≤ m b.start := by
    apply Time.nonincrease hs.1 (hc.cont.mono (Icc_subset_Icc_right hs.2))
    intro u hu
    obtain ⟨v,hv,hfall⟩ := hc.falls u ⟨hu.1,hu.2.trans_le hs.2⟩
    exact ⟨v,hv,hfall.trans (neg_nonpos.mpr hc.rate.le)⟩
  exact h.uncut_slice hs (hp s hs) (hg s hs) hsub hN he₁ hH hη
    ⟨hc.pos s hs,Cusp.Hierarchy.clock_le_one hc hs⟩ (hmono.trans hm₀)
    (htrial s hs) (hfloor s hs) (hjets s hs)

/-- The restriction for the normal flux has exactly the input type of
`faces_prefix`. The other restriction is used to remove the cutoff. -/
theorem CollarJets.for_faces (h : k.CollarJets b B) (hN : 23 ≤ k.N)
    (hfloor : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi,
      b.weight z < 1 ∨ b.slope z ≠ 0 → η*ε^4 ≤ k.q.J (k.F (event s z))) :
    ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
      let x := event s z
      η*ε^4 ≤ k.q.J (k.F x) ∧ ∀ α ∈ Hierarchy.positive k.N,
        ‖pulledStateJet k.q k.F α x‖ ≤ B := by
  intro s hs z hz hn
  refine ⟨hfloor s hs z hz (Or.inr hn),?_⟩
  intro α hα
  obtain ⟨hl,hu⟩ := uncut_orders hN hα
  exact (h s hs z hz (Or.inr hn) α hl hu).1

theorem Periodic.uncut_of_trial {c₀ P R U K C : ℝ} (h : k.Periodic b)
    (hp : b.On (fun x => k.Core x (m (x none)) ε M L c₀ P R U K C))
    (hg : b.On k.Germs) (hc : Time.Clock m b.start b.stop c)
    (hsub : Icc b.lo b.hi ⊆ Icc A D) (hN : 23 ≤ k.N)
    (hH : 0 ≤ H) (hη : 0 < η) (hm₀ : m b.start ≤ H*ε^50)
    (htrial : ∀ s ∈ Icc b.start b.stop, k.energy b m s ≤ E)
    (hfloor : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi,
      b.weight z < 1 ∨ b.slope z ≠ 0 → η*ε^4 ≤ k.q.J (k.F (event s z)))
    (hjets : k.CollarJets b B) :
    ∀ s ∈ Icc b.start b.stop,
      k.UncutMass b ε (m s) s (uncutPrice k.N M L E H η B A D) := by
  have he₁ := (hp b.start (left_mem_Icc.mpr b.time) b.lo (left_mem_Icc.mpr b.sides)).transport.small
  exact (h.regular hp hg).uncut_of_trial (fun s hs z hz => (hp s hs z hz).point) hg hc
    hsub hN he₁ hH hη hm₀ htrial (fun s hs z hz hn => hfloor s hs z hz (Or.inl hn))
    (fun s hs z hz hn => hjets s hs z hz (Or.inl hn))

open LowerMaterial
open Divergence (dt)

/-- For a canonical pair of periods the two wall signs or a strictly
bent, separated entrance suffice. The exterior test remains available. -/
theorem Periodic.spatialTest {ρ V : ℝ} (h : k.Periodic b)
    (hr : 0 < ρ) (hV : 0 < V)
    (lo : ∀ j : Fin 2, b.lo j.succ = 0) (up : ∀ j : Fin 2, b.hi j.succ = 2*Real.pi)
    (boundary : k.EntryBend b ε ∨ k.WallSigns b ∨ k.ExteriorJets b ε ρ V) :
    k.SpatialTest b ε ρ V := by
  have shift (j : Fin 2) : b.shift j = (2*Real.pi) • PressureRows.dy j := by
    rw [Box.shift,up,lo,sub_zero]
    rfl
  rcases or_assoc.mpr boundary with geom | exterior
  · exact SpatialTest.of_geometry hr hV lo up (fun j => by rw [← shift]; exact h.graph j)
      (fun j x => by rw [← shift]; exact h.translated j x) geom
  · exact exterior.spatialTest

/-- Specialize the shrinking-box window only after fixing the order and
the trial price. No assumption about the uncut mass or pressure jets
inside the box is made. -/
theorem pressure_jets_of_trial_spatial (A D : PressureEnergy.Space) (N : ℕ)
    (M L E H η B c₀ Δ P V B₀ : ℝ) (hN : 23 ≤ N)
    (hH : 0 ≤ H) (hη : 0 < η) (hc₀ : 0 < c₀) (hd : 0 < Δ)
    (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (b : Box), Icc b.lo b.hi ⊆ Icc A D →
      Δ*ε^2 ≤ b.hi 0 - b.lo 0 →
      P ≤ (b.hi 1 - b.lo 1) * (b.hi 2 - b.lo 2) →
    ∀ (k : Cut) (w : RowBounds) (c ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      ε ≤ 1 → c₀*ε ≤ c → k.N = N → B₀+1 ≤ w.low →
      (∀ z : Cell b, k.t (event b.start z) = 0) →
      ContDiff ℝ ∞ k.g → m b.start ≤ H*ε^50 → Time.Clock m b.start b.stop c →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) →
      k.Regular b → b.On (k.AtPoint ε M L) → b.On k.Germs →
      (∀ s ∈ Icc b.start b.stop, k.energy b m s ≤ E) →
      (∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        η*ε^4 ≤ k.q.J (k.F (event s z))) →
      (∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        ∀ α : Word, 0 < α.length → α.length ≤ k.N →
          ‖pulledStateJet k.q k.F α (event s z)‖ ≤ B ∧
          ‖pulledPositionJet k.q k.F α (event s z)‖ ≤ B) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.SpatialTest b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  filter_upwards [pressure_jets_of_shrinking_mass_spatial A D (uncutPrice N M L E H η B A D)
    H c₀ Δ P V B₀ hH hc₀ hd hp hB₀] with ε hwin
  intro b hsub hw ha k w c ρ m he₁ hc hk hlow hzero hl hm₀ hclock hs hreg hpoint hg
    htrial hfloor hjets hr hv hi spatial
  have ht := (hpoint b.start (left_mem_Icc.mpr b.time) b.lo (left_mem_Icc.mpr b.sides)).clock
  have hmass := hreg.uncut_of_trial hpoint hg hclock hsub (hN.trans_eq hk.symm)
    he₁ hH hη hm₀ htrial hfloor hjets
  rw [hk] at hmass
  exact hwin b hsub hw ha k w c ρ he₁ hc (by omega) hlow ht hzero hl hm₀ hclock hs
    (fun s ht z hz => (hpoint s ht z hz).spacing) hmass hr hv hi spatial

/-- Legacy specialization for callers with exterior segment data. -/
theorem pressure_jets_of_trial (A D : PressureEnergy.Space) (N : ℕ)
    (M L E H η B c₀ Δ P V B₀ : ℝ) (hN : 23 ≤ N)
    (hH : 0 ≤ H) (hη : 0 < η) (hc₀ : 0 < c₀) (hd : 0 < Δ)
    (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (b : Box), Icc b.lo b.hi ⊆ Icc A D →
      Δ*ε^2 ≤ b.hi 0 - b.lo 0 →
      P ≤ (b.hi 1 - b.lo 1) * (b.hi 2 - b.lo 2) →
    ∀ (k : Cut) (w : RowBounds) (c ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      ε ≤ 1 → c₀*ε ≤ c → k.N = N → B₀+1 ≤ w.low →
      (∀ z : Cell b, k.t (event b.start z) = 0) →
      ContDiff ℝ ∞ k.g → m b.start ≤ H*ε^50 → Time.Clock m b.start b.stop c →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) →
      k.Regular b → b.On (k.AtPoint ε M L) → b.On k.Germs →
      (∀ s ∈ Icc b.start b.stop, k.energy b m s ≤ E) →
      (∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        η*ε^4 ≤ k.q.J (k.F (event s z))) →
      (∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        ∀ α : Word, 0 < α.length → α.length ≤ k.N →
          ‖pulledStateJet k.q k.F α (event s z)‖ ≤ B ∧
          ‖pulledPositionJet k.q k.F α (event s z)‖ ≤ B) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.ExteriorJets b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  filter_upwards [pressure_jets_of_trial_spatial A D N M L E H η B c₀ Δ P V B₀ hN hH hη hc₀ hd hp hB₀] with ε run
  intro b sub width area k w c ρ m small rate order budget zero clock cap falls
    smooth regular point germs trial floor collar region two initial exterior
  exact run b sub width area k w c ρ small rate order budget zero clock cap falls
    smooth regular point germs trial floor collar region two initial exterior.spatialTest

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.uncut_of_trial
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Periodic.uncut_of_trial
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.pressure_jets_of_trial_spatial
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.pressure_jets_of_trial
