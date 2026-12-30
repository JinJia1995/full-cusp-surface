import MHDFourCusp.HighIncomingFace
import MHDFourCusp.EntranceTerminal

/-!
# Four conditional terminal conclusions from one Cauchy datum

All four entrances and their estimates precede the continuation
hypothesis. The four last strips are allowed to have different
lengths and different bounds. Their endpoints are strictly ordered.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}
open MHD.PressureWord.Hierarchy (energy augmented direct sliceSup damping)
open MHD.PressureWord.Closing (Constants)
open MHD.PressureEnergy (event)
open MHD.PressureWord.Top (μ)
variable {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ E I X Y Z O J S₀ : ℝ}


open MHD.CartesianEnergy (Localized SmallData Arrival)

theorem ordered {b : Family → Box} (h : PlaneEndpoint.Separated ε τ x)
    (hs : ε < PlaneEndpoint.gap) (ht : ε^50 < 1/4)
    (ha : ∀ i, (b i).start = τ i - ε^50)
    (hu : ∀ i, (b i).stop - (b i).start ≤ (51/49)*ε^50) :
    StrictAnti (fun i => (b i).stop) := by
  intro i j hij
  have hl : 1 < τ i - τ j := (one_lt_div h.positive |>.mpr hs).trans (h.delay _ _ hij)
  linarith only [hl,ht,ha i,ha j,hu j,(b i).time]

def TimingError (i : Family) (ε τ L ρ K Y : ℝ) (b : Box) :=
  ε*i.k * |b.stop-τ| ≤ Leading.shift i L ρ * ε^52 +
    (K*ε^2 + TerminalTrace.radius (fraction i*ε) Y ((51/49)*ε^50)) * (b.stop-b.start)

/-- The derivative cost may grow as fast as the inverse twenty-second
power of the amplitude in this time estimate. -/
def modulusPrice (i : Family) (D : ℝ) :=
  2*D / fraction i * Real.sqrt ((1+1/20)*fraction i*(51/49))

theorem rate_budget (he : 0 < ε) (hu : ε ≤ 1) (hY : 0 ≤ Y) (hc : Y*ε^22 ≤ D) :
    TerminalTrace.radius (fraction i*ε) Y ((51/49)*ε^50) ≤ modulusPrice i D * ε^2 := by
  have hf := fraction_pos i
  let A := (1+1/20)*fraction i*(51/49)
  have ha : 0 ≤ A := by unfold A; positivity
  have hs : ((1+1/20)*(fraction i*ε))*((51/49)*ε^50) ≤ A * (ε^25)^2 := by
    calc
      _ = A * (ε^25)^2 * ε := by unfold A; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul ha,Real.sqrt_sq (pow_pos he _).le] at hr
  refine (mul_le_mul_of_nonneg_left hr
    (div_nonneg (mul_nonneg zero_le_two hY) (mul_pos hf he).le)).trans ?_
  change 2*Y / (fraction i*ε) * (Real.sqrt A * ε^25) ≤ 2*D / fraction i * Real.sqrt A * ε^2
  calc
    _ = 2*(Y*ε^22)/fraction i * Real.sqrt A * ε^2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem TimingError.sharp {b : Box} {s : ℝ} (e : TimingError i ε s L ρ K Y b)
    (he : 0 < ε) (hu : ε ≤ 1) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hc : Y*ε^22 ≤ D)
    (cap : b.stop-b.start ≤ (51/49)*ε^50) :
    |b.stop-s| ≤ ((Leading.shift i L ρ + (51/49)*(K + modulusPrice i D))/i.k)*ε^51 := by
  have hD := (mul_nonneg hY (pow_pos he 22).le).trans hc
  have hp : 0 ≤ modulusPrice i D := by
    have := fraction_pos i
    unfold modulusPrice
    positivity
  have h₁ := add_le_add (le_refl (K*ε^2)) (rate_budget (i := i) he hu hY hc)
  have hh := mul_le_mul h₁ cap (sub_nonneg.mpr b.time) (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos he i.k_pos)
  refine (e.trans (add_le_add le_rfl hh)).trans_eq ?_
  have := i.k_pos
  field_simp
  ring

theorem LastStrip.prediction {g : PressureRows.Chart} {b : Box}
    (p : LastStrip i ε κ Y (perturbedProblem ε ξ) B (chart u w ρ) b g)
    (h : EntranceTime ε C τ) (hh : Fits ε (τ i) δ B) (hd : δ ≤ ρ/4) (hp : 0 < ρ)
    (hc : TubeBounds ε ρ L K i τ B (chart u w ρ)) (hs : Strip B (chart u w ρ) id)
    (hr : Rates ε ρ K τ i (actualChart u w ρ t))
    (cap : b.stop-b.start ≤ (51/49)*ε^50) (ng : TerminalTrace.NoGap b g) :
    TimingError i ε (τ i) L ρ K Y b := by
  have hi : B.start ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    constructor <;> linarith only [hh.start,h.short,pow_pos h.pos 50]
  have hspeed : TerminalTrace.RateAtStart b g (ε*i.k) (K*ε^2) := by
    intro z
    have hb : z.val ∈ Icc B.lo B.hi := p.agrees.cell ▸ z.property
    have hl : |z.val 0| < ρ/2 := (hh.labels hb).trans_lt (by linarith only [hd,hp])
    change |TerminalTrace.spacingMap (jet [none] (state g) (event b.start z)) + ε*i.k| ≤ _
    rw [← jet_linear (p.regular.smooth (t := b.start) ⟨le_rfl,p.regular.before⟩ z).packed,
      p.agrees.time]
    have hg : g.J =ᶠ[𝓝 (event B.start z)] (chart u w ρ).J :=
      (p.agrees.state_germ _ hb).mono (fun _ he => congrArg (fun q : Q => q.2.1.1) he)
    rw [space_event] at hg ⊢
    have ha := hg.trans (spacing_germ (u := u) t hi hl _)
    have he := DFunLike.congr_fun (ha.fderiv_eq (𝕜 := ℝ)) Divergence.dt
    change |fderiv ℝ g.J _ Divergence.dt + ε*i.k| ≤ _
    rw [he]
    exact (hr.labels _ hi _ _ hl).1
  have he := p.regular.predict ng cap hspeed
  rw [p.agrees.initialMinimum hs p.regular] at he
  have ht : b.start = τ i - ε^50 := p.agrees.time.trans hh.start
  have eq : ε*i.k * (b.stop - τ i) =
      (μ B (chart u w ρ) B.start - i.k*ε^51) -
        (μ B (chart u w ρ) B.start - ε*i.k*(b.stop-b.start)) := by
    rw [ht]
    ring
  unfold TimingError
  rw [← abs_of_pos (mul_pos h.pos i.k_pos), ← abs_mul,eq]
  exact (abs_sub _ _).trans (add_le_add hc.entrance he)

/-- On a single prefix, the same modulus applies to the spacing and
its second derivative. This estimate allows either bound to be
checked on the incoming face. -/
theorem prefix_change {b : Box} {f : PressureRows.Chart} {Y c H : ℝ}
    (h : TerminalTrace.Controlled b f c Y) (ht : b.stop-b.start ≤ H)
    {α : PressureWord.Word} (ha : α.length ≤ 13) (z : Top.Cell b) :
    |jet α f.J (event b.stop z) - jet α f.J (event b.start z)| ≤
      TerminalTrace.radius c Y H := by
  obtain ⟨cut,u,r,R,D,A,M,C,n,tube,hn,emb,hC,hc,hm,hy⟩ := h
  have hl := left_mem_Icc.mpr b.time
  have hr := right_mem_Icc.mpr b.time
  have hh := TerminalTrace.holder emb hC tube hn hc hm hr hl ha z.property
  let w := Sobolev.path f α z b.stop - Sobolev.path f α z b.start
  have he : |w.2.1.1| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  have hc₀ := tube.rate
  have hY := (Sobolev.factor_nonneg _ hC A M).trans hy
  have h₁ : |w.2.1.1| ≤ TerminalTrace.radius c Y H := (he.trans hh).trans
    (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le_two) hc₀.le)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by positivity)))
      (Real.sqrt_nonneg _) (by positivity))
  have eq (s) (hs : s ∈ Icc b.start b.stop) :
      jet α f.J (event s z) = (Sobolev.path f α z s).2.1.1 :=
    jet_linear (tube.smooth s hs z z.property).packed TerminalTrace.spacingMap α
  rw [eq _ hr,eq _ hl]
  exact h₁

theorem Restartable.of_drift {P₁ : FullBoundary.Problem 2 State}
    {f g : PressureRows.Chart} {S : Set ℝ} {j σ : ℝ}
    (hi : 0 < B.start) (ha : MatchesFace B f B g)
    (hφ : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ)
    (he : g.e = branch i ε)
    (curv : ∀ z ∈ Icc B.lo B.hi, σ ≤ Hierarchy.curvature f (event B.start z))
    (edge : ∀ z ∈ Icc B.lo B.hi, z 0 = B.lo 0 ∨ z 0 = B.hi 0 → j ≤ f.J (event B.start z))
    (hσ : TerminalTrace.radius (fraction i*ε) Y (2*ε^50) < σ)
    (hj : TerminalTrace.radius (fraction i*ε) Y (2*ε^50) < j)
    (hr : TerminalTrace.Restart S (μ B g) B.start (B.start + 2*ε^50))
    (hp : ∀ s ∈ S, ∀ h : B.start ≤ s,
      TerminalTrace.Controlled (TerminalTrace.through B s h) g (fraction i*ε) Y ∧
      ∀ z : Top.Cell B, state g (event s z) ∈ rangeSet κ R ∧
        ∃ d : Development P₁, g.graph (event s z) ∈ d.dom ∧
          g.u =ᶠ[𝓝 (g.graph (event s z))] d.sol) :
    Restartable i ε κ Y P₁ B f g := by
  let m := TerminalTrace.radius (fraction i*ε) Y (2*ε^50)
  refine ⟨hi,ha,hφ,he,S,R,σ-m,j-m,sub_pos.mpr hσ,sub_pos.mpr hj,hr,?_⟩
  intro s hs h
  obtain ⟨k,km⟩ := hp s hs h
  refine ⟨k,fun z => ⟨(km z).1,?_,?_,(km z).2⟩⟩
  all_goals
    have eq : g.J =ᶠ[𝓝 (event B.start z)] f.J := (ha.state_germ z z.property).mono
      (fun _ h₁ => congrArg TerminalTrace.spacingMap h₁)
    have len : s-B.start ≤ 2*ε^50 := sub_le_iff_le_add'.mpr (hr.bounds hs).2
    have estimate (α : PressureWord.Word) (hα : α.length ≤ 13) :
        jet α f.J (event B.start z) - m ≤ jet α g.J (event s z) := by
      rw [← (jet_congr eq α).eq_of_nhds]
      have hh : |jet α g.J (event s z) - jet α g.J (event B.start z)| ≤ m :=
        prefix_change k len hα z
      linarith only [(abs_le.mp hh).1]
  · exact (sub_le_sub_right (curv _ z.property) m).trans
      (estimate TerminalTrace.second (by decide))
  · intro hz
    exact (sub_le_sub_right (edge _ z.property hz) m).trans (estimate [] (by decide))

theorem four_from_data (hN : 6 ≤ N) (hq : 260 ≤ q) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K κ H M V G : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      (∀ i, LowRadius i (κ i) (H i)) ∧ (∀ i, 0 < M i ∧ 0 < V i ∧ 0 < G i) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∃ (Y Z C₀ : Family → ℝ) (n₀ : Family → ℕ),
        (∀ i, Orders i ε (κ i) (stateBound i ρ L (κ i) (M i)) (V i)
          (Y i) (Z i) (C₀ i) (n₀ i)) ∧
        (∀ i, ∀ n ≥ max 16 (n₀ i), ∀ S ≥ (1:ℝ),
          Nonempty (Plan i ε ρ δ L (κ i) (M i) (V i) (G i) (Y i) (Z i) S n)) ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∃ w : ∀ i, Reference ε 1 R U τ a x i,
          (∀ i, PlaneGap ε 1 R ρ L U τ a x i (w i) ∧
            Incoming q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i)
              (box ε (τ i) hd) u (w i) ∧
            EstimatesFor i ε ρ δ L (κ i) (M i) (V i) (G i) (Y i) (Z i) (n₀ i)
              (box ε (τ i) hd) (chart u (w i) ρ)) ∧
          ∀ (g : Family → PressureRows.Chart) (cost : Family → ℝ),
            (∀ i, Restartable i ε (κ i) (cost i) (perturbedProblem ε ξ)
              (box ε (τ i) hd) (chart u (w i) ρ) (g i)) →
            ∃ b : Family → Box, StrictAnti (fun i => (b i).stop) ∧
              ∀ i, (b i).start = τ i - ε^50 ∧
                (b i).stop - (b i).start ≤ (51/49)*ε^50 ∧
                TimingError i ε (τ i) L ρ (K i) (cost i) (b i) ∧
                TerminalTrace.Forms u (b i) (g i) (fraction i*ε) (cost i) := by
  obtain ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,hw,hd,hh⟩ :=
    estimates_from_data hN hq
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,κ,H,M,V,G,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hκ,hM,hw,hd,?_⟩
  filter_upwards [hh,eventually_all.mpr (fun i => tiny_shift i L ρ),
    Ioo_mem_nhdsGT PlaneEndpoint.gap_pos] with ε hε hsmall hgap
  obtain ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,ho,hp,sol⟩ := hε
  refine ⟨T,U,τ,a,x,d,h,Y,Z,C₀,n₀,ho,hp,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arr,all⟩ := sol ξ loc sz div
  choose w hchoice using all
  have hin (i : Family) : PlaneGap ε 1 R ρ L U τ a x i (w i) ∧
      Incoming q ρ δ L (κ i) (M i) (K i) (H i) (V i) (G i) (Y i) (Z i) (n₀ i)
        (box ε (τ i) hd) u (w i) ∧
      EstimatesFor i ε ρ δ L (κ i) (M i) (V i) (G i) (Y i) (Z i) (n₀ i)
        (box ε (τ i) hd) (chart u (w i) ρ) := by
    obtain ⟨hg,_,_,_,_,_,m,k,_⟩ := hchoice i
    exact ⟨hg,m,k⟩
  refine ⟨u,arr,w,hin,?_⟩
  intro g cost hs
  choose b p using fun i => (hs i).last
  have cap (i : Family) := (p i).duration h.time.pos (hin i).2.1.strip
    (initial_upper (hin i).2.1.clock (hsmall i))
  refine ⟨b,ordered h.ready.formation.endpoints.separation hgap.2 h.time.short
    (fun i => (p i).agrees.time) cap,?_⟩
  intro i
  have final := (p i).formation h.time.pos (hκ i) arr.greatest (hin i).2.1.strip
    (initial_upper (hin i).2.1.clock (hsmall i))
  refine ⟨(p i).agrees.time,cap i,?_,final⟩
  obtain ⟨_,_,_,_,_,_,dyn,hz⟩ := final
  obtain ⟨_,t,_,_,_,rates,_⟩ := hchoice i
  exact (p i).prediction h.time (box_fits h.time.pos _ hd) hw hρ.1
    (hin i).2.1.clock (hin i).2.1.strip rates (cap i) (dyn.contact.mp hz)


end MHDFourCusp.Terminal.EntranceCell
end
