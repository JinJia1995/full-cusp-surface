import MHDFourCusp.RestartFromCauchyData
import MHDFourCusp.HighCauchyWithMagnetic

/-! Construct the continuation charts from the same Cauchy data as the
trial inequalities. No additional existence hypothesis is placed on the
positive-spacing prefix. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open CartesianEnergy (perturbedProblem Arrival Localized SmallData)
open PressureEnergy (Box event)
open TerminalTrace (through)
open OrderChoice (Setup)
open scoped Topology

variable {p : Setup} {n N q p₀ P : ℕ} {ε F : ℝ} {A W X C Y Wb η : Family → ℝ}

/-- The physical chart for each of the four families is part of the
conclusion, and all four graphs refer to the one Cauchy development. -/
def CauchyFormationMagnetic (p : Setup) (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
    (A W X Y : Family → ℝ) : Prop :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∃ w : ∀ i, Reference ε 1 p.R U τ a x i,
        (∀ i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
          HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i)
            (box ε (τ i) p.label) u (w i)) ∧
        (∀ i, let B := box ε (τ i) p.label
              Icc B.start B.stop ⊆ physicalPrefixes (perturbedProblem ε ξ) B (chart u (w i) p.ρ)) ∧
        ∃ (g : Family → PressureRows.Chart) (b : Family → Box), StrictAnti (fun i => (b i).stop) ∧
          ∀ i, PositiveSpacingContinuation (perturbedProblem ε ξ) (box ε (τ i) p.label)
            (chart u (w i) p.ρ) (g i) i ε ∧
            (b i).start = τ i - ε^50 ∧
            (b i).stop - (b i).start ≤ (51/49)*ε^50 ∧
            |(b i).stop - τ i| ≤ timingConstant p Y i * ε^51 ∧
            |sInf (Set.range (TerminalTrace.delay (box ε (τ i) p.label) (chart u (w i) p.ρ))) -
              ((b i).stop - (b i).start)| ≤ delayCost i (Y i) * ε^72 * Real.sqrt ε ∧
            IncomingMagnetic u (b i) (g i) (b i).stop ∧
            TerminalTrace.Forms u (b i) (g i) (fraction i*ε) (Y i/ε)

set_option maxHeartbeats 2000000 in
theorem formation_from_buffered_cauchy_with_magnetic (hh : p.high_with_magnetic_slices n N q ε F p₀ P A W X C Wb η)
    (hn : 16 ≤ n) (hq : 54 ≤ q) (hY : ∀ i, 0 < Y i) (hu : ε ≤ 1)
    (hgap : ε < PlaneEndpoint.gap) (hWb : ∀ i, 0 < Wb i)
    (hAW : ∀ i, 1 ≤ A i ∧ 0 < W i)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i))
    (hRes : ∀ i, ReserveSmall i ε p.ρ p.L (p.κ i) (p.M i) p.J)
    (hClose : ∀ i, CloseSlices i p.δ (2*A i) (ceiling (C i) (W i)) ε)
    (hc : ∀ i, Criterion i ε p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (Y i) (2*A i)
      (ceiling (C i) (W i)))
    {V : Family → ℝ} (hm : ∀ (i : Family) {B b : Box} {f g : PressureRows.Chart},
      ReadyFace i B f p.δ ε (p.K i) → MatchesFace B f b g →
      16 ≤ n → Strip b g id →
      (∀ s, ∀ hs : s ∈ Icc b.start b.stop, s-b.start ≤ 2*ε^50 →
        (∃ r R D, Top.Tube (through b s hs.1) g id MHD.rest r R D (fraction i*ε)) →
        Scaled (through b s hs.1) g n (2*A i) (ceiling (C i) (W i)) ε) →
      b.stop-b.start < (51/49)*ε^50 ∧ Result i b g id ε (V i)) :
    CauchyFormationMagnetic p n N q ε F p₀ P A W X Y := by
  obtain ⟨T,U,τ,a,x,d,I,Z,h,sol⟩ := hh
  refine ⟨T,U,τ,a,x,d,I,Z,h,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  choose w hchoice using hall
  have hin (i : Family) : PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
        (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i)
        (box ε (τ i) p.label) u (w i) := by
    obtain ⟨hg,t,_,_,cell,_,_⟩ := hchoice i
    exact ⟨hg,cell⟩
  have cont (i : Family) : ∃ g : PressureRows.Chart,
      PositiveSpacingContinuation (perturbedProblem ε ξ) (box ε (τ i) p.label)
        (chart u (w i) p.ρ) g i ε := by
    obtain ⟨_,t,_,_,cell,ready,test⟩ := hchoice i
    let B := box ε (τ i) p.label
    let f := chart u (w i) p.ρ
    have hb : 0 < B.start := (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset (h.time.last i))).1.1.le)
    have hb' : B.start < B.stop := by
      change τ i-ε^50 < τ i-7*ε^50/8
      linarith only [pow_pos h.time.pos 50]
    have hTest (g) (hg : MatchingEntrance B f g) :
        SliceTest (perturbedProblem ε ξ) B g i ε (2*A i) (ceiling (C i) (W i)) n :=
      (test g hg.face hg.position (hg.branch.trans rfl)).2.1
    have hBound : BddAbove (reachedTimes u B f) :=
      reachedTimes_bdd hTest (fun hFace hs ht => hm i ready hFace hn hs ht)
    have hdε : 0 < ε^26+ε^49 := add_pos (pow_pos h.time.pos _) (pow_pos h.time.pos _)
    have hW4 : 0 ≤ Wb i/4 := div_nonneg (hWb i).le (by norm_num)
    let Lx := (w i).Φ (B.start,B.lo 0)-Wb i/2
    let Rx := (w i).Φ (B.start,B.hi 0)+Wb i/2
    refine continuation_from_buffered_cauchy (L := Lx) (R := Rx)
      (L' := Lx+Wb i/4) (R' := Rx-Wb i/4) (η := η i)
      arr.greatest (p.spectral i).toRadius h.time.pos hb
      hdε (le_add_of_nonneg_right hW4)
      (sub_le_self _ hW4) rfl rfl cell.automatic_prefix hb' hBound ?_
    intro g hg b hb j hj hHist
    obtain ⟨hBuff,_,hBand,hEnd,_⟩ :=
      (test g hg.face hg.position (hg.branch.trans rfl)).2.2 b hb j hj hHist
    exact ⟨hBuff,hBand,hEnd⟩
  choose g hs using cont
  refine ⟨u,arr,w,hin,fun i => (hin i).2.automatic_prefixes,g,?_⟩
  have restart (i : Family) :
      Restartable i ε (p.κ i) (Y i/ε) (perturbedProblem ε ξ)
        (box ε (τ i) p.label) (chart u (w i) p.ρ) (g i) := by
    obtain ⟨hg,t,entrance,rates,cell,_,test⟩ := hchoice i
    have m := hs i
    have trial := (test (g i) m.face m.position m.branch_eq).1
    have e := cell.extension hn hu (show A i ≤ 2*A i by linarith only [(hAW i).1])
      (hAW i).2 (mc i) (hRes i) (hClose i)
      ⟨m.face,m.position,m.branch_eq,m.solution,m.coordinate,trial,m.later⟩
    exact cell.restart_of_slices h entrance hg p.width (box_fits h.time.pos _ p.label)
      hq (hc i) e.matches_face e.position e.branch_eq rates hn e.slices e.progress
  choose b last using fun i => (restart i).last
  have cap (i : Family) := (last i).duration h.time.pos (hin i).2.strip
    (initial_upper (hin i).2.clock (hc i).ready.shift)
  refine ⟨b,ordered h.ready.formation.endpoints.separation hgap h.time.short
    (fun i => (last i).agrees.time) cap,?_⟩
  intro i
  have mag : IncomingMagnetic u (b i) (g i) (b i).stop := by
    have wlast := last i
    let B := box ε (τ i) p.label
    have hstart : (b i).start = B.start := wlast.agrees.time
    have hcell : Icc (b i).lo (b i).hi = Icc B.lo B.hi := wlast.agrees.cell
    have hBlo : B.lo ∈ Icc (b i).lo (b i).hi := by
      rw [hcell]
      exact ⟨le_rfl,B.sides⟩
    have hloB : (b i).lo ∈ Icc B.lo B.hi := by
      rw [← hcell]
      exact ⟨le_rfl,(b i).sides⟩
    have hBhi : B.hi ∈ Icc (b i).lo (b i).hi := by
      rw [hcell]
      exact ⟨B.sides,le_rfl⟩
    have hhiB : (b i).hi ∈ Icc B.lo B.hi := by
      rw [← hcell]
      exact ⟨(b i).sides,le_rfl⟩
    have hlo : (b i).lo = B.lo := le_antisymm hBlo.1 hloB.1
    have hhi : (b i).hi = B.hi := le_antisymm hhiB.2 hBhi.2
    have hmu (t : ℝ) : Top.μ B (g i) t = Top.μ (b i) (g i) t := by
      unfold Top.μ
      congr 1
      ext a
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨⟨z.1,hcell.symm ▸ z.2⟩,rfl⟩
      · rintro ⟨z,rfl⟩
        exact ⟨⟨z.1,hcell ▸ z.2⟩,rfl⟩
    obtain ⟨_,_,_,_,_,_,getSlice⟩ := hchoice i
    have m := hs i
    intro t ht z hz
    obtain ⟨v,htv,hv⟩ := exists_between ht.2
    have hV : v ∈ Ico (b i).start (b i).stop := ⟨(ht.1.trans htv).le,hv⟩
    let spacing := wlast.regular.spacing
    let j := Top.μ (b i) (g i) v
    obtain ⟨z₀,hz₀⟩ := (spacing.minimum v hV).1
    have hj : 0 < j := by
      change 0 < Top.μ (b i) (g i) v
      rw [← hz₀]
      exact spacing.pos v hV z₀
    have hbefore : B.start < v := hstart ▸ (ht.1.trans htv)
    have hist (s) (hs' : s ∈ Ioo B.start v) :
        s ∈ physicalPrefixes (perturbedProblem ε ξ) B (g i) ∧
        j ≤ Top.μ B (g i) s := by
      have ha : (b i).start ≤ s := hstart.symm ▸ hs'.1.le
      have ht' : s ∈ Ico (b i).start (b i).stop := ⟨ha,hs'.2.trans hv⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,tube,_⟩ := wlast.regular.pieces s ht'
      have regular : Strip (through B s hs'.1.le) (g i) id := by
        refine ⟨?_,fun _ _ _ _ => contDiffAt_id,?_,?_⟩
        · intro a ha' x hx
          exact tube.smooth a ⟨hstart.symm ▸ ha'.1,ha'.2⟩ x (hcell.symm ▸ hx)
        · simpa only [Box.shift,through,hlo,hhi] using tube.solution
        · simpa only [Box.shift,through,hlo,hhi] using tube.coordinate
      have hp : s ∈ physicalPrefixes (perturbedProblem ε ξ) B (g i) := by
        refine ⟨hs'.1.le,regular,?_⟩
        intro a ha' x
        exact wlast.development.2 a
          ⟨hstart.symm ▸ ha'.1,ha'.2.trans_lt ht'.2⟩ ⟨x.1,hcell.symm ▸ x.2⟩
      obtain ⟨zs,hez⟩ := (spacing.minimum s ht').1
      refine ⟨hp,?_⟩
      rw [hmu,← hez]
      exact ((spacing.minimum v hV).2 ⟨zs,rfl⟩).trans
        ((le_add_of_nonneg_right (mul_nonneg spacing.speed.le (sub_nonneg.mpr hs'.2.le))).trans
          (spacing.squeeze v hV s ⟨ha,hs'.2.le⟩ zs).1)
    obtain ⟨_,_,_,_,hM⟩ :=
      (getSlice (g i) m.face m.position m.branch_eq).2.2 v hbefore j hj hist
    exact hM div t ⟨hstart ▸ ht.1,htv⟩ z (hcell ▸ hz)
  have final := (last i).formation h.time.pos (p.spectral i) arr.greatest (hin i).2.strip
    (initial_upper (hin i).2.clock (hc i).ready.shift)
  refine ⟨hs i,(last i).agrees.time,cap i,?_,
    (last i).delay_estimate h.time.pos (hY i) (hin i).2.strip
      (initial_upper (hin i).2.clock (hc i).ready.shift),mag,final⟩
  obtain ⟨_,_,_,_,_,_,dyn,hz⟩ := final
  obtain ⟨_,t,_,rates,_,_,_⟩ := hchoice i
  have prediction := (last i).prediction h.time (box_fits h.time.pos _ p.label)
    p.width p.range.1 (hin i).2.clock (hin i).2.strip rates (cap i) (dyn.contact.mp hz)
  exact prediction.sharp h.time.pos hu (p.constants i).2.2.2.1.le
    (div_pos (hY i) h.time.pos).le (trace_scaled_le (hY i) h.time.pos hu) (cap i)

def CauchyFormationMagneticOrders (p : Setup) : Prop :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+10, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∃ Y : Family → ℝ, (∀ i, 0 < Y i) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), CauchyFormationMagnetic p n N q ε F p₀ P A W X Y

set_option maxHeartbeats 1000000 in
theorem cauchy_formation_magnetic_orders (h : p.all_orders_with_magnetic_slices C)
    (mc : ∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) :
    CauchyFormationMagneticOrders p := by
  intro n hn
  have hn16 := (show 16 ≤ 32 by decide).trans ((p.order .leftFast).size.trans hn)
  obtain ⟨A,W,X,Wb,η,hw,h₀⟩ := h n hn
  refine ⟨A,W,X,fun i => ⟨(hw i).1,(hw i).2.1,(hw i).2.2.1⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,h₁⟩ := h₀ N hN q hq
  obtain ⟨Y,hY,h₂⟩ := criteria p (fun i => 2*A i) (fun i => ceiling (C i) (W i))
  choose V hVp hv using fun i => matching_prefixes i p.δ p.label (p.K i) (2*A i) (ceiling (C i) (W i))
  have hV := eventually_all.mpr hv
  have hr := eventually_all.mpr (fun i =>
    reserve_small i p.ρ p.L (p.M i) p.J (p.spectral i).pos)
  have hc := eventually_all.mpr (fun i =>
    close_slices i p.δ (2*A i) (ceiling (C i) (W i)) p.label)
  refine ⟨F,k,P,hF,hP,Y,hY,?_⟩
  filter_upwards [h₁,h₂,hr,hc,hV,Ioo_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT PlaneEndpoint.gap_pos] with ε hh hCrit hRes hClose hMatch hu hg
  exact formation_from_buffered_cauchy_with_magnetic hh hn16 (by omega) hY hu.2.le hg.2
    (fun i => (hw i).2.2.2.1) (fun i => ⟨(hw i).1,(hw i).2.1⟩) mc hRes hClose hCrit
    (fun i {B b} {f g} hR hM hn hS hT => hMatch i hR hM hn hS hT)

theorem four_from_cauchy_with_magnetic : ∃ (p : Setup) (C : Family → ℝ),
    (∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) ∧
    CauchyFormationMagneticOrders p := by
  obtain ⟨p,h⟩ := OrderChoice.choose_setup
  obtain ⟨C,hc⟩ := p.mass_controls
  exact ⟨p,C,hc,cauchy_formation_magnetic_orders (p.higher_with_magnetic_slices h hc) hc⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.four_from_cauchy_with_magnetic

