import StrongCell
import StrongCylinder
import StrongExterior
import StrongInitial
import JetDevelopment
import PrefixDevelopment

/-!
# The spatial derivatives before the first singularity

Fix b < T and choose r strictly between them. All sufficiently late
solutions live beyond r. The distance r-b gives the slice bound needed
to start the comparison. The same smooth representatives then work for
every spatial cell and every time in [0,b].
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Entry SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable {k : ℕ} {L P D₀ c T : ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L}
  {p : Normal.Symbols (Fin n) E} {U : Space n → E}

/-- All conclusions use one sequence of physical solutions. The smooth
representatives in `SobolevSlab` may depend on the closed time interval. -/
def StrongApproximation (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E) (f : ℝ → E) (N : ℕ)
    (P D₀ T : ℝ) (U : Space n → E) : Prop :=
  ∃ (Tᵢ : ℕ → ℝ) (W : ℕ → Space n → E),
    (∀ i, 0 < Tᵢ i) ∧ Tendsto Tᵢ atTop (𝓝 T) ∧
    (∀ i j, Function.Periodic (W i) ((axes hr period hp).period j)) ∧
    (∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → W i x = f (longitudinal n x)) ∧
    (∀ i x, time n x ∈ Ico 0 (Tᵢ i) → ContDiffAt ℝ ∞ (W i) x ∧ equation A D (W i) x) ∧
    (∀ x, time n x ∈ Ico 0 T → Tendsto (fun i => W i x) atTop (𝓝 (U x))) ∧
    ∀ b ∈ Ico 0 T,
      CylinderCauchy hr period hp (N-1) W b ∧
      SobolevSlab period N U W b ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x, time n x ∈ Icc 0 b → a < |longitudinal n x| →
        U x = f (longitudinal n x) ∧ ∀ i, b < Tᵢ i → W i x = U x

set_option maxHeartbeats 5100000 in
theorem strong_prefix (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (law : aux.Compatible (some 0) (fun i : Fin n => some i.succ) p A)
    (compact : IsCompact H) (safe : H ⊆ Ω) (hc : 0 < c)
    (hN : 2*sob (n+1)+2 ≤ N) (pre : Reg.Region e none (Axes.origin e none) (spatial n) E k N L)
    (widths : ∀ i, i ≠ 0 → pre.up i-pre.lo i = upper R period i-lower R i)
    (left : pre.lo 0 < P-D₀) (right : P+D₀ < pre.up 0)
    {Tᵢ : ℕ → ℝ} {fᵢ W : ℕ → Space n → E}
    (sm₀ : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (out : ∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → fᵢ i x = (f ∘ longitudinal n) x)
    (per₀ : ∀ i j, Function.Periodic (fᵢ i) ((axes hr period hp).period j))
    (J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up))
    (jets : ∀ β ∈ Cell.spatialWords (none : Index n) (N+1), Tendsto (fun i =>
      Reg.smoothJet e pre.lo pre.up (Axes.origin e none) (spatial n) 0 (fᵢ i) (sm₀ i) β)
      atTop (𝓝 (J β)))
    (app : PastApproximation (axes hr period hp) aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c Tᵢ fᵢ W)
    (lim : Tendsto Tᵢ atTop (𝓝 T))
    (values : ∀ x, time n x ∈ Ico 0 T → Tendsto (fun i => W i x) atTop (𝓝 (U x)))
    (b : ℝ) (hb : b ∈ Ico 0 T) :
    CylinderCauchy hr period hp (N-1) W b ∧ SobolevSlab period N U W b ∧
    SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) W b := by
  obtain ⟨r,gap,lt⟩ := exists_between hb.2
  have live : ∀ᶠ i in atTop, r < Tᵢ i := lim.eventually (lt_mem_nhds lt)
  have later : ∀ᶠ i in atTop, b < Tᵢ i := live.mono fun _ hi => gap.trans hi
  obtain ⟨V,sm,per,same⟩ := slab_extensions app.per app.past later
  obtain ⟨M,bound⟩ := app.bound (c*(r-b)) (mul_pos hc (sub_pos.mpr gap))
  have good : ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b →
      (∀ᶠ y in 𝓝 x, equation A p.D (V i) y) ∧
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (V i) (time n x) M := by
    filter_upwards [live,same] with i hi eq
    intro x hx
    have here : time n x ∈ Ico 0 (Tᵢ i) := ⟨hx.1,hx.2.trans_lt (gap.trans hi)⟩
    have dist : r-b ≤ Tᵢ i-time n x := sub_le_sub hi.le hx.2
    exact ⟨law.equation ((app.phys i x here).congr (eq x hx.2)).2,
      (bound i _ here (mul_le_mul_of_nonneg_left dist hc.le)).germ
        (fun z hz => eq z (hz.trans_le hx.2))⟩
  have trace : ∀ᶠ i in atTop, ∀ x, time n x = 0 → V i x = fᵢ i x :=
    same.mono fun i eq x hx => (eq x (hx.trans_le hb.1)).eq_of_nhds.trans (app.trace i x hx)
  have initial := strong_initial hr hp pre widths left right fᵢ sm₀ out per₀ J jets V sm trace
  obtain ⟨a,ha,tail⟩ := strong_tail app out hb.1
  obtain ⟨m,valid⟩ := eventually_atTop.mp (later.and same)
  have cau := strong_comparison hr hp sys prof compact safe b hb.1 M V sm per good hN initial a ha
    ⟨m,fun i hi j hj x ht far => by
      rw [((valid i hi).2 x ht.2).eq_of_nhds,((valid j hj).2 x ht.2).eq_of_nhds]
      exact tail i (valid i hi).1 j (valid j hj).1 x ht far⟩
  have point (x) (hx : time n x ∈ Icc 0 b) : Tendsto (fun i => V i x) atTop (𝓝 (U x)) :=
    (values x ⟨hx.1,hx.2.trans_lt hb.2⟩).congr'
      (same.mono fun _ eq => (eq x hx.2).eq_of_nhds.symm)
  have top := strong_top hr hp sys prof compact safe b hb.1 M V sm per good hN initial
  have low := cau.lower sm (show 2*sob (n+1)+1 ≤ N-1 by omega)
  exact ⟨cau.germ same,sobolev_slab hr hp (by omega) b V sm cau top U W same point,
    (low.germ same).slice (right_mem_Icc.mpr hb.1)⟩

set_option maxHeartbeats 4600000 in
theorem strong_development (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (law : aux.Compatible (some 0) (fun i : Fin n => some i.succ) p A)
    (compact : IsCompact H) (safe : H ⊆ Ω) (hc : 0 < c) (hN : 2*sob (n+1)+2 ≤ N)
    (widths : ∀ i : Fin n, pre.up i.succ-pre.lo i.succ = period i)
    (left : pre.lo 0 < P-D₀) (right : P+D₀ < pre.up 0)
    {J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up)}
    (dev : ClassicalDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U) :
    JetDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U ∧
    StrongApproximation hr period hp A p.D f N P D₀ T U := by
  obtain ⟨u,sm,out,per,jets,Tᵢ,W,lim,app,sol,path⟩ := dev
  have side (i : Fin (n+1)) (hi : i ≠ 0) :
      pre.up i-pre.lo i = upper R period i-lower R i := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => simpa only [upper,lower,Fin.cases_succ,sub_zero] using widths j
  have all := strong_prefix sys prof law compact safe hc hN pre side left right sm out per
    J jets app lim sol.values
  have full : LimitSolution (axes hr period hp) aux (cylinderVolume hr period hp)
      (limitField u) W T U :=
    ⟨sol.trace,sol.per,sol.continuous,sol.regular,sol.phys,fun b hb => (all b hb).2.2,
      sol.values,sol.jets⟩
  refine ⟨⟨u,sm,out,per,jets,Tᵢ,W,lim,app.toApproximation,full,path⟩,
    Tᵢ,W,app.pos,lim,app.per,?_,?_,sol.values,?_⟩
  · exact fun i x hx far => (app.trace i x hx).trans (out i x hx far)
  · exact fun i x hx => ⟨app.smooth i x hx,(law.equation (app.phys i x hx).2).self_of_nhds⟩
  intro b hb
  obtain ⟨a,ha,far⟩ := strong_exterior prof app out hb.1
  refine ⟨(all b hb).1,(all b hb).2.1,a,ha,?_⟩
  intro x hx outside
  have h : U x = f (longitudinal n x) := tendsto_nhds_unique_of_eventuallyEq
    (sol.values x ⟨hx.1,hx.2.trans_lt hb.2⟩) tendsto_const_nhds
    ((lim.eventually (lt_mem_nhds hb.2)).mono fun i hi => far i hi x hx outside)
  exact ⟨h,fun i hi => (far i hi x hx outside).trans h.symm⟩

end Cusp.Cartesian
