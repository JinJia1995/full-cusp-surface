import MHDFourCusp.TiltedJointUniform
import MHDFourCusp.TiltedJointTrial
import MHDFourCusp.PressureTracePrefix
import MHDFourCusp.ClockVariationProfile

/-!
# Removal of the trial energy on the tilted positive prefix

Restrict only the upper time of the box. The pressure chart, spatial
cell, clock minimum, multiplier, order, entrance and spatial test
are unchanged. First contact is applied to the *actual tested energy*.
The regular fluxes, local point conditions, spatial test
and the incoming jets are still hypotheses, not continuation results.
-/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event Flux)
open PressureRows (Axis dy db Eigen)
open Divergence (dt)
open LowerMaterial
open Recovery.Product
open TerminalTrace (through)
open MHDFourCusp.Terminal.ClockVariation (cutoff variation_on_parent)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open scoped ContDiff

variable {b : Box} {k : Cut} {s : ℝ}

theorem Periodic.regular_of_profile {δ ε M L : ℝ} (h : k.Periodic b)
    (hc : LowerMatrix.Profile k.cut δ) (hp : b.On (k.AtPoint ε M L))
    (hg : b.On k.Germs) : k.Regular b := by
  refine h.regular_of_point hp hg ?_
  intro u hu z hz
  have sm := (hg u hu z hz).smooth
  exact (PressureEnergy.Solution.frame_C1 sm.valid (cut := k.cut) hc.smooth.contDiffAt
    (sm.speed.of_le (by decide)) (sm.vector.of_le (by simp)) k.ν).1

private theorem on_through {P : Point → Prop} (h : b.On P)
    (hs : s ∈ Icc b.start b.stop) : (through b s hs.1).On P :=
  fun u hu => h u (Icc_subset_Icc_right hs.2 hu)

private theorem flux_through {f : Flux} (h : b.RegularFlux f)
    (hs : s ∈ Icc b.start b.stop) : (through b s hs.1).RegularFlux f :=
  ⟨on_through h.smooth hs,h.periodic⟩

theorem Regular.through_time (h : k.Regular b) (hs : s ∈ Icc b.start b.stop) :
    k.Regular (through b s hs.1) :=
  ⟨fun α hα => flux_through (h.low α hα) hs,fun α hα => flux_through (h.high α hα) hs,
    fun α hα => flux_through (h.aux α hα) hs⟩

theorem EntryData.through_time {B : Box} {i : Family} {ψ : Point → ℝ} {δ ε K G : ℝ}
    (h : k.EntryData b B i ψ δ ε K G) (hs : s ∈ Icc b.start b.stop) :
    k.EntryData (through b s hs.1) B i ψ δ ε K G :=
  ⟨h.face,h.cell,h.origin,h.time,h.zero,h.lapse,h.profile,h.fixed,h.bound,on_through h.chart hs⟩

theorem EntryData.germs {B : Box} {i : Family} {ψ : Point → ℝ} {δ ε K G : ℝ}
    (h : k.EntryData b B i ψ δ ε K G)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y) : b.On k.Germs := by
  have hg := profile_smooth h.lapse h.profile
  have zero (v : Point) (hzero : ∀ x, PressureRows.D v ψ x = 0) (x : Point) :
      PressureRows.D v k.g x = 0 := by
    rw [h.lapse,lowerLapse_derivative ψ ε x v (h.profile.differentiable (by simp) x),
      hzero,mul_zero]
  intro u hu z hz
  exact ⟨(h.chart u hu z hz).self_of_nhds,hg.contDiffAt,hg.contDiffAt,
    Eventually.of_forall (zero dt h.fixed),
    Eventually.of_forall (zero db fun x =>
      invariant_derivative ψ x db (h.profile.differentiable (by simp) x) (hnormal x))⟩

/-- E is tested on the entrance slice only. The two-jet bound precedes
the order and the thirteen-jet bound precedes the width. No first-jet
drift is prescribed on the slab. -/
theorem positive_from_entry_family (i : Family) (e : Eigen) {K W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hX : IsCompact X)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = B₀+1 ∧
    ∀ (c δ G₀ L₁ H₁ Λ K₀ G₁ : ℝ), 0 < c → 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ ∧
    ∀ (A₀ A₁ : PressureEnergy.Space) (M L E P Y : ℝ),
      0 < E → 0 < P → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ, Ξ.Mem ψ →
      (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
      (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    ∀ (k : Cut) (b B : Box) (σ r r₁ r₂ r₃ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.N = N → k.t = t → k.q.e = w.e.scaled ε →
      k.ν = ν₀/ε → LowerMatrix.Profile k.cut (Δ*ε^2) →
      b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2) →
      k.EntryData b B i ψ σ ε K₀ G₁ → PressureTrace i B k.q ε r₁ r₂ →
      k.Periodic b → b.On (fun x => x ∈ X) →
      (∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4) →
      b.On (fun x => k.Incoming x ε D c r) →
      Icc b.lo b.hi ⊆ Icc A₀ A₁ → Δ*ε^2 ≤ b.hi 0-b.lo 0 →
      P ≤ (b.hi 1-b.lo 1)*(b.hi 2-b.lo 2) →
      (Δ/2)*ε^2 ≤ r₃ → b.χ = cutoff r₃ →
      k.Regular b → b.On (k.AtPoint ε M L) →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.energy b m b.start ≤ E →
      ∀ s ∈ Icc b.start b.stop,
        k.energy b m s < 4*E ∧
        k.energy b m s + (∫ u in b.start..s,
          b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m b.start + Q₀*ε^45) := by
  obtain ⟨n,hn,cal⟩ := uniform_from_entry_family i e t Ξ reg hΩ hX ht hb hy
    hD (show 1 ≤ V+1 by linarith only [hV]) hρ
  refine ⟨n,hn,?_⟩
  intro N hN B₀ hB
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN (B₀+1) (add_le_add hB le_rfl)
  refine ⟨w,we,wK,wu,?_⟩
  intro c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν₀,hΔ,hsize,plan,win⟩ := prices c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν₀,hΔ,hsize,plan,?_⟩
  intro A₀ A₁ M L E P Y hE hP hY
  obtain ⟨Z,_,variation⟩ := variation_on_parent A₀ A₁
  obtain ⟨Q₀,hwin⟩ := win (Δ/2) Y Z (half_pos hΔ) hY
  refine ⟨Q₀,?_⟩
  have hfee : ∀ᶠ ε : ℝ in 𝓝[>] 0, Q₀*ε^45 < E :=
    eventually_nhdsWithin_of_eventually_nhds
      ((show ContinuousAt (fun x : ℝ => Q₀*x^45) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using hE))
  have hjet := entry_jets_of_trial_spatial i A₀ A₁ N M L (4*E) Y Δ P V B₀ K₀ G₁ (Δ/2)
    (by omega) (half_pos hΔ) hΔ hP (hV.trans hB)
  filter_upwards [hwin,hjet,hfee,Ioo_mem_nhdsGT zero_lt_one] with ε hbound hjets hq he
  intro ψ mem htime hnormal k b B σ r r₁ r₂ r₃ m hk hkt heq hν hcut hlabel entry trace per hx hspeed hi
    hsub hwidth harea hw hχ regular point collar spatial region two initial start
  have germs := entry.germs hnormal
  have hv : Hierarchy.cutVariation b ≤ Z := by
    unfold Hierarchy.cutVariation Box.slope
    rw [hχ]
    refine variation b.sides hsub ((mul_pos (half_pos hΔ) (pow_pos he.1 2)).trans_le hw) ?_
    intro z hz
    have hf := hlabel b.start (left_mem_Icc.mpr b.time) z hz
    change |k.F (event b.start (⟨z,hz⟩ : Cell b)) (some 0)| ≤ Δ*ε^2 at hf
    rw [entry.entry_point,LowerMatrix.label] at hf
    change |z 0| ≤ Δ*ε^2 at hf
    linarith only [hf,hw]
  obtain ⟨J,V₁,slab,_,_,positive,_⟩ := entry.spacing_slab he.1 he.2.le
  have cm := Spacing.continuous_min slab
  have pm (s) (hs : s ∈ Icc b.start b.stop) : 0 < m s := by
    obtain ⟨z,hz⟩ := (slab.least s hs).1
    exact (positive s hs z).trans_eq hz
  have cf : ContinuousOn (k.energy b m) (Icc b.start b.stop) :=
    ((part_cont regular.low cm pm).add (part_cont regular.high cm pm)).add
      (part_cont regular.aux cm pm)
  have step (s) (hs : s ∈ Icc b.start b.stop)
      (trial : ∀ u ∈ Icc b.start s, k.energy b m u ≤ 4*E) :
      0 ≤ (∫ u in b.start..s, b.mass (k.dissipation m (clockFactor i*ε)) u) ∧
      k.energy b m s + (∫ u in b.start..s, b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
        2*(k.energy b m b.start + Q₀*ε^45) := by
    let b' := through b s hs.1
    have inc := Icc_subset_Icc_right (a := b.start) hs.2
    have col : k.CollarJets b' Y := fun u hu => collar u (inc hu)
    have space : k.SpatialTest b' ε ρ (V+1) := fun u hu => spatial u (inc hu)
    have ep := entry.through_time hs
    obtain ⟨drift,jets⟩ := hjets b' B k w ψ σ r₁ r₂ r₃ ρ hk wu.ge ep trace hw hχ
      hsub hwidth harea (regular.through_time hs) (on_through point hs) (on_through germs hs)
      trial col region two initial space
    have periodic : k.Periodic b' := ⟨per.time,per.lapse,per.graph,per.ambient⟩
    refine hbound ψ mem htime hnormal k b' B σ r r₁ r₂ r₃ hk hkt heq hν hcut (on_through hlabel hs)
      ep trace periodic (on_through hx hs) hspeed (on_through hi hs) drift jets hw hχ hv ?_ s
      (right_mem_Icc.mpr hs.1)
    intro u hu z hz hne α hα
    obtain ⟨hl,hg⟩ := uncut_orders (by omega : 23 ≤ k.N) hα
    exact (col u hu z hz (Or.inr hne) α hl hg).1
  have strict := Continuation.first_contact (cf.sub continuousOn_const)
    (show k.energy b m b.start - 4*E < 0 by linarith only [start,hE]) (by
      intro s hs trial
      obtain ⟨hd,hi'⟩ := step s hs fun u hu => sub_nonpos.mp (trial u hu)
      linarith only [hd,hi',start,hq])
  intro s hs
  exact ⟨sub_neg.mp (strict s hs),(step s hs fun u hu =>
    (sub_neg.mp (strict u (Icc_subset_Icc_right hs.2 hu))).le).2⟩

/-- Specialization to the singleton family. -/
theorem positive_from_entry (i : Family) (e : Eigen) {K W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {D V ρ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = B₀+1 ∧
    ∀ (c δ G₀ L₁ H₁ Λ K₀ G₁ : ℝ), 0 < c → 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ ∧
    ∀ (A₀ A₁ : PressureEnergy.Space) (M L E P Y : ℝ),
      0 < E → 0 < P → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (k : Cut) (b B : Box) (σ r r₁ r₂ r₃ : ℝ),
      let m := cutMinimum b (k.q.J ∘ k.F)
      k.N = N → k.t = t → k.q.e = w.e.scaled ε →
      k.ν = ν₀/ε → LowerMatrix.Profile k.cut (Δ*ε^2) →
      b.On (fun x => |k.F x (some 0)| ≤ Δ*ε^2) →
      k.EntryData b B i ψ σ ε K₀ G₁ → PressureTrace i B k.q ε r₁ r₂ →
      k.Periodic b → b.On (fun x => x ∈ X) →
      (∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4) →
      b.On (fun x => k.Incoming x ε D c r) →
      Icc b.lo b.hi ⊆ Icc A₀ A₁ → Δ*ε^2 ≤ b.hi 0-b.lo 0 →
      P ≤ (b.hi 1-b.lo 1)*(b.hi 2-b.lo 2) →
      (Δ/2)*ε^2 ≤ r₃ → b.χ = cutoff r₃ →
      k.Regular b → b.On (k.AtPoint ε M L) →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (k.normalizedTrace ε (event b.start z)) (ε^4) ⊆ w.region) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B₀) →
      k.energy b m b.start ≤ E →
      ∀ s ∈ Icc b.start b.stop,
        k.energy b m s < 4*E ∧
        k.energy b m s + (∫ u in b.start..s,
          b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m b.start + Q₀*ε^45) := by
  obtain ⟨n,hn,cal⟩ := positive_from_entry_family i e t (.fixed ψ hψ) reg hΩ hX ht hb hy hD hV hρ
  refine ⟨n,hn,?_⟩
  intro N hN B₀ hB
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN B₀ hB
  refine ⟨w,we,wK,wu,?_⟩
  intro c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,win⟩ := prices c δ G₀ L₁ H₁ Λ K₀ G₁ hc hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro A₀ A₁ M L E P Y hE hP hY
  obtain ⟨Q₀,ev⟩ := win A₀ A₁ M L E P Y hE hP hY
  exact ⟨Q₀,ev.mono fun _ all => all ψ (ClockProfiles.fixed_mem ψ hψ) htime hnormal⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.positive_from_entry
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.positive_from_entry_family
