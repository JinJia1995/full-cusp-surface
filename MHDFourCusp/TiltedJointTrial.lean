import MHDFourCusp.TiltedJointPackedClock
import MHDFourCusp.TiltedJointEntryCollar
import MHDFourCusp.TiltedJointUncut

/-!
# Pressure jets from the physical trial energy

The incoming pressure face supplies both the time jet and the geometric
collar. A trial bound on the *cut* energy pays for the packed integral
on each prefix of the doubled drift barrier. Only after improving this
barrier is the pressure-jet estimate applied on the entire box.
-/
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology MeasureTheory
open scoped ContDiff

private theorem trial_margins (i : Family) (K H η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 1 ∧
      K*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε ∧
      fastFactor i * (H/clockFactor i) * ε^46 ≤ η := by
  obtain ⟨r,hr,hr₁,margin⟩ := four_clock_margin (fun _ => K+1)
  obtain ⟨a,ha,_,stay⟩ := four_collar_margin (fun _ => H) (fun _ => η) (fun _ => hη)
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT ha] with ε hε hε'
  have he₁ := hε.2.le.trans hr₁
  refine ⟨⟨hε.1,he₁⟩,?_,stay ε hε.1 hε'.2.le i⟩
  have hpow : ε^5 ≤ ε^2 := pow_le_pow_of_le_one hε.1.le he₁ (by decide)
  linarith only [margin ε hε.1 hε.2.le i,hpow]

/-- Quantities needed on a single slice. Neither the prefix endpoint
nor the slice needs to lie strictly before the end of the box. -/
private theorem trial_slice {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {J R : ℝ → Y → ℝ} {m : ℝ → ℝ} {a b u s ε K H η : ℝ} {i : Family}
    (slab : Spacing.Slab J R m a b) (he : 0 < ε)
    (hsmall : K*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hmargin : fastFactor i * (H/clockFactor i) * ε^46 ≤ η)
    (hcap : m a ≤ H*ε^50) (hin : ∀ z, |R a z + ε*i.k| ≤ K*ε^2)
    (hu : u ∈ Icc a b) (hc : Time.Clock m a u (clockFactor i*ε))
    (hd : ∀ t ∈ Icc a u, ∀ z, |R t z - R a z| ≤ 2*ε^5)
    (hs : s ∈ Icc a u) :
    m s ∈ Ioc 0 1 ∧ m s ≤ H*ε^50 ∧ ∀ z, 2*η*ε^4 ≤ J a z → η*ε^4 ≤ J s z := by
  have hmono : m s ≤ m a := by
    apply Time.nonincrease hs.1 (hc.cont.mono (Icc_subset_Icc_right hs.2))
    intro v hv
    obtain ⟨q,hq,hfall⟩ := hc.falls v ⟨hv.1,hv.2.trans_le hs.2⟩
    exact ⟨q,hq,hfall.trans (neg_nonpos.mpr hc.rate.le)⟩
  exact ⟨⟨hc.pos s hs,Cusp.Hierarchy.clock_le_one hc hs⟩,hmono.trans hcap,
    trial_collar slab hu hc he hsmall hmargin hcap hin hd hs⟩

open LowerMaterial
open PressureEnergy (Box event)
open Recovery.Product
open MHDFourCusp.Terminal.ClockVariation (cutoff)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)

/-- Uniform in the physical box, chart and lapse. No clock, bound for
the uncut mass, or estimate for the drift is an input. -/
theorem entry_jets_of_trial_spatial (i : Family) (A D : PressureEnergy.Space) (N : ℕ)
    (M L E B Δ P V B₀ K G d : ℝ) (hN : 23 ≤ N) (hd : 0 < d) (hΔ : 0 < Δ)
    (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (b bk : Box) (k : Cut) (w : RowBounds) (ψ : Point → ℝ) (σ r₁ r₂ r₃ ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.N = N → B₀+1 ≤ w.low → k.EntryData b bk i ψ σ ε K G →
      PressureTrace i bk k.q ε r₁ r₂ → d*ε^2 ≤ r₃ → b.χ = cutoff r₃ →
      Icc b.lo b.hi ⊆ Icc A D → Δ*ε^2 ≤ b.hi 0 - b.lo 0 →
      P ≤ (b.hi 1 - b.lo 1) * (b.hi 2 - b.lo 2) →
      k.Regular b → b.On (k.AtPoint ε M L) → b.On k.Germs →
      (∀ s ∈ Icc b.start b.stop, k.energy b m s ≤ E) → k.CollarJets b B →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.SpatialTest b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  let H := (51/50:ℝ)*i.k
  let η := collarFloor i d
  let K₀ := (1+G)*K + G*i.k
  let E₀ := uncutPrice N M L E H η B A D
  have hH : 0 ≤ H := mul_nonneg (by norm_num) i.k_pos.le
  have hη : 0 < η := collarFloor_pos i hd
  filter_upwards [trial_margins i K₀ H η hη,
    packed_clock (X := State) A D (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      E₀ H Δ P B₀ K₀ hH hΔ hp hB₀ i,
    pressure_jets_of_trial_spatial A D N M L E H η B (clockFactor i) Δ P V B₀ hN hH hη
      (clockFactor_pos i) hΔ hp hB₀] with ε hε hclock hjets
  obtain ⟨⟨he,he₁⟩,hsmall,hmargin⟩ := hε
  intro b bk k w ψ σ r₁ r₂ r₃ ρ m hk hlow h htrace hw hχ hsub hwidth harea
    hreg hpoint hg htrial hcollar hr hv hi spatial
  have hN' : 23 ≤ k.N := hN.trans_eq hk.symm
  have hside : ∀ j, b.lo j < b.hi j :=
    Fin.cases (sub_pos.mp ((mul_pos hΔ (pow_pos he 2)).trans_le hwidth)) b.period
  have ha := left_mem_Icc.mpr b.time
  have hcap : m b.start ≤ H*ε^50 := h.initial_cap he he₁
  obtain ⟨J,R,slab,eq,_,hpos,hin⟩ := h.spacing_slab he he₁
  have hsmooth := profile_smooth h.lapse h.profile
  let f := state k.q ∘ k.F
  have field (s) (hs : s ∈ Icc b.start b.stop) (z : Cell b) :
      J s z = k.q.J (k.F (event s z)) ∧ R s z = (jet [none] f (event s z)).2.1.1 ∧
      0 < J s z ∧ ∀ᶠ y in 𝓝 (event s z), ContDiffAt ℝ ∞ f y := by
    have near := material_packed_near hsmooth (h.chart s hs z z.property)
    exact ⟨(eq s hs z).1,(eq s hs z).2.trans
      (jet_linear near.self_of_nhds TerminalTrace.spacingMap [none]),hpos s hs z,near⟩
  have initial (z : Cell b) : J b.start z ≤ 1 ∧ |R b.start z + ε*i.k| ≤ K₀*ε^2 :=
    ⟨(eq _ ha z).1.trans_le (hpoint _ ha z z.property).spacing,hin z⟩
  have slice (u) (hu : u ∈ Icc b.start b.stop) (hc : Time.Clock m b.start u (clockFactor i*ε))
      (hdrift : ∀ t ∈ Icc b.start u, ∀ z, |R t z - R b.start z| ≤ 2*ε^5)
      (s) (hs : s ∈ Icc b.start u) :
      m s ∈ Ioc 0 1 ∧ m s ≤ H*ε^50 ∧ ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        η*ε^4 ≤ k.q.J (k.F (event s z)) := by
    obtain ⟨hm,hms,hfloor⟩ := trial_slice slab he hsmall hmargin hcap hin hu hc hdrift hs
    refine ⟨hm,hms,?_⟩
    intro z hz hn
    let y : Cell b := ⟨z,hz⟩
    have hj : 2*η*ε^4 ≤ J b.start y := by
      rw [(eq _ ha y).1,h.entry_point y]
      exact h.initial_collar he hd hw hχ htrace.floor z hz (Or.inl hn)
    exact (hfloor y hj).trans_eq (eq s (Icc_subset_Icc_right hu.2 hs) y).1
  have mass (u) (hu : u ∈ Icc b.start b.stop) (hc : Time.Clock m b.start u (clockFactor i*ε))
      (hdrift : ∀ t ∈ Icc b.start u, ∀ z, |R t z - R b.start z| ≤ 2*ε^5)
      (s) (hs : s ∈ Icc b.start u) : k.UncutMass b ε (m s) s E₀ := by
    have ht := Icc_subset_Icc_right hu.2 hs
    obtain ⟨hm,hms,hfloor⟩ := slice u hu hc hdrift s hs
    have hmass := hreg.uncut_slice ht (hpoint s ht) (hg s ht) hsub hN' he₁ hH hη hm hms
      (htrial s ht) hfloor (fun z hz hn => hcollar s ht z hz (Or.inl hn))
    rw [hk] at hmass
    exact hmass
  obtain ⟨hc,_,hdrift,_⟩ := hclock b.lo b.hi hsub hside hwidth harea b.start b.stop m k.N
    f (k.q.J ∘ k.F) (pulledPositionJet k.q k.F) J R b.time (by omega) hcap slab
    field initial hi (fun u hu hc _ hd => mass u hu hc hd)
  have hdoubled (s) (hs : s ∈ Icc b.start b.stop) (z : Cell b) :
      |R s z - R b.start z| ≤ 2*ε^5 :=
    (hdrift s hs z).trans (by linarith only [pow_pos he 5])
  exact hjets b hsub hwidth harea k w (clockFactor i*ε) ρ he₁ le_rfl hk hlow h.zero hsmooth
    hcap hc h.chart hreg hpoint hg htrial
    (fun s hs => (slice b.stop (right_mem_Icc.mpr b.time) hc hdoubled s hs).2.2)
    (fun s hs z hz hn => hcollar s hs z hz (Or.inl hn)) hr hv hi spatial

/-- Legacy specialization for callers with exterior segment data. -/
theorem entry_jets_of_trial (i : Family) (A D : PressureEnergy.Space) (N : ℕ)
    (M L E B Δ P V B₀ K G d : ℝ) (hN : 23 ≤ N) (hd : 0 < d) (hΔ : 0 < Δ)
    (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (b bk : Box) (k : Cut) (w : RowBounds) (ψ : Point → ℝ) (σ r₁ r₂ r₃ ρ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.N = N → B₀+1 ≤ w.low → k.EntryData b bk i ψ σ ε K G →
      PressureTrace i bk k.q ε r₁ r₂ → d*ε^2 ≤ r₃ → b.χ = cutoff r₃ →
      Icc b.lo b.hi ⊆ Icc A D → Δ*ε^2 ≤ b.hi 0 - b.lo 0 →
      P ≤ (b.hi 1 - b.lo 1) * (b.hi 2 - b.lo 2) →
      k.Regular b → b.On (k.AtPoint ε M L) → b.On k.Germs →
      (∀ s ∈ Icc b.start b.stop, k.energy b m s ≤ E) → k.CollarJets b B →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.ExteriorJets b ε ρ (V+1) →
      b.On (fun x => k.FirstDrift x ε) ∧
        b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) := by
  filter_upwards [entry_jets_of_trial_spatial i A D N M L E B Δ P V B₀ K G d hN hd hΔ hp hB₀] with ε run
  intro b bk k w ψ σ r₁ r₂ r₃ ρ m order budget entry trace radius cutoff
    sub width area regular point germs trial collar region two initial exterior
  exact run b bk k w ψ σ r₁ r₂ r₃ ρ order budget entry trace radius cutoff
    sub width area regular point germs trial collar region two initial exterior.spatialTest

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.entry_jets_of_trial_spatial
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.entry_jets_of_trial
