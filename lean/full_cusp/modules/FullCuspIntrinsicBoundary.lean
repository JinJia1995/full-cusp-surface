import FullCuspPatch

/-!
# From a fixed speed to the intrinsic maximal development

Only the incoming solution and its regular extensions need the compact
state buffer. On their domains the propagation cone lies in the fixed
comparison cone. Thus these domains remain past-complete for the actual
system. The greatest intrinsic development contains them and may be
larger. The blow-up along each incoming characteristic is unchanged.
-/
namespace Cusp.FullBoundary

open Set Filter Cartesian FullAtlas
open scoped Topology
noncomputable section

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Problem n V} {M : V → LocalEnergy.Form V} {W : Set V} {ν : ℝ}

/-- The time coordinate already has unit speed along the physical arc.
Along its part in the old domain the intrinsic velocity bound therefore
qualifies this very same arc for fixed-cone completeness. -/
def Development.intrinsic (sys : Branch.Symmetric P.A P.D M P.Ω)
    (H : ∀ v ∈ P.Ω, P.B v = propagation P M v) (safe : W ⊆ P.Ω)
    (hn : 1 ≤ ν) (speed : SpeedBound P M W ν) (d : Development (fixedCone P W ν)) :
    Development P where
  dom := d.dom
  sol := d.sol
  nonneg := d.nonneg
  relative := d.relative
  initial := d.initial
  segment := d.segment
  periodic := d.periodic
  shift := d.shift
  safe := fun _ hp => safe (d.safe hp)
  trace := d.trace
  smooth := d.smooth
  solves := d.solves
  complete := by
    intro γ a b ha hab arc live
    apply d.complete ha hab (γ := γ) _ live
    refine ⟨arc.cont,arc.time_eq,arc.ac,?_⟩
    filter_upwards [arc.speed] with t ht ht'
    have here := d.safe (live (Ioo_subset_Ioc_self ht'))
    apply contains_propagation sys safe hn speed _ here
    rw [← H _ (safe here)]
    exact ht ht'

/-- Every point on a positive roof is approached vertically from below. -/
theorem roof_closure_below {T : Y n → ℝ} (pos : ∀ y, 0 < T y) :
    roof T ⊆ closure (below T) := by
  intro p hp
  have ht : 0 < time n p := by rw [show time n p = _ from hp]; exact pos _
  have path : Tendsto (vertical p) (𝓝[<] (time n p)) (𝓝 p) := by
    simpa only [vertical_self] using
      ((continuous_vertical p).continuousAt (x := time n p)).continuousWithinAt
        (s := Iio (time n p)) |>.tendsto
  apply mem_closure_of_tendsto path
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  simp only [below,mem_setOf_eq,time_vertical,vertical,transverse_event,time_event]
  exact ⟨hs.1.le,hs.2.trans_eq hp⟩

/-- Local equality on the strict incoming side transfers blow-up to the
larger development, with no speed or compactness assumption on it. -/
theorem contact_of_incoming {T : Y n → ℝ} {u : Space n → V} (pos : ∀ y, 0 < T y)
    (g : Chart u T) (d : Development P) (sub : below T ⊆ d.dom)
    (agree : EqOn d.sol u (below T)) (y : Y n) : g.contact y ∈ frontier d.dom := by
  have hpath : ∀ᶠ s in 𝓝[<] (T y), g.path y s ∈ below T ∧ 0 < time n (g.path y s) := by
    filter_upwards [Ioo_mem_nhdsLT (pos y)] with s hs
    simpa only [Chart.path,below,mem_setOf_eq,time_event,transverse_event]
      using (show (0 ≤ s ∧ s < T y) ∧ 0 < s from ⟨⟨hs.1.le,hs.2⟩,hs.1⟩)
  have in_closure : g.contact y ∈ closure d.dom :=
    mem_closure_of_tendsto (g.path_limit y) (hpath.mono fun _ hs => sub hs.1)
  have big : Tendsto (fun s => ‖Chain.directional e (some 0) d.sol (g.path y s)‖)
      (𝓝[<] (T y)) atTop := by
    apply (g.path_blowup y).congr'
    filter_upwards [hpath] with s hs
    have near : below T ∈ 𝓝 (g.path y s) := by
      have rel := below_relative pos g.top
      exact mem_of_superset (inter_mem (world_nhds hs.2) (rel.mem_nhds (Or.inr hs.1)))
        (fun _ h => omit_neg h.1 h.2)
    have eq : d.sol =ᶠ[𝓝 (g.path y s)] u := eventually_of_mem near (fun _ h => agree h)
    simp only [Chain.directional,eq.fderiv_eq]
  have ht : 0 < time n (g.contact y) := by simpa [Chart.contact] using pos y
  exact ⟨in_closure,fun h => blowup_excludes d ht (g.path_limit y) big (interior_subset h)⟩

theorem intrinsic_of_fixed_boundary (sys : Branch.Symmetric P.A P.D M P.Ω)
    (H : ∀ v ∈ P.Ω, P.B v = propagation P M v) (compat : Compatible P)
    (safe : W ⊆ P.Ω) (hn : 1 ≤ ν) (speed : SpeedBound P M W ν)
    {T : Y n → ℝ} {u : Space n → V} (pos : ∀ y, 0 < T y)
    (g : Chart u T) (f : Development (fixedCone P W ν))
    (sub : below T ⊆ f.dom) (agree : EqOn f.sol u (below T))
    (exact_boundary : frontier f.dom ∩ roof T = range g.contact) :
    ∃ d : Development P, Greatest d ∧ d.dom = unionDom P ∧ below T ⊆ d.dom ∧
      EqOn d.sol u (below T) ∧ frontier d.dom ∩ roof T = range g.contact := by
  let f₀ := f.intrinsic sys H safe hn speed
  let d := greatest compat f₀
  have hd : Greatest d := greatest_property compat f₀
  have inc : f.dom ⊆ d.dom := (hd f₀).1
  have same : EqOn d.sol u (below T) := fun _ hx => ((hd f₀).2 (sub hx)).trans (agree hx)
  refine ⟨d,hd,rfl,sub.trans inc,same,Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx,roofx⟩
    rw [← exact_boundary]
    exact ⟨⟨closure_mono sub (roof_closure_below pos roofx),fun h => hx.2 (interior_mono inc h)⟩,
      roofx⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨contact_of_incoming pos g d (sub.trans inc) same y,by simp [roof,Chart.contact]⟩

/-- Compact control is only required to build the initial extensions.
The comparison and the maximality statement concern the full system. -/
theorem intrinsic_sharp_boundary [FiniteDimensional ℝ V]
    (sys : Branch.Symmetric P.A P.D M P.Ω)
    (H : ∀ v ∈ P.Ω, P.B v = propagation P M v) (compat : Compatible P)
    (cp : IsCompact W) (safe : W ⊆ P.Ω) (hn : 1 ≤ ν) (speed : SpeedBound P M W ν)
    (hp : ∀ i, 0 < P.period i) {K : Set V} (compact : IsCompact K) (buffer : K ⊆ interior W)
    {T : Y n → ℝ} {u : Space n → V}
    (classicalSol : Overlap.Classical P.A P.D K T u)
    (base : ∀ p, time n p = 0 → u p = P.g p)
    (topPeriod : ∀ i : Fin n, Function.Periodic T (P.period i • (Pi.single i 1 : Y n)))
    (fieldPeriod : ∀ i : Fin n, ∀ p ∈ below T, u (p + P.period i • e (some i.succ)) = u p)
    (pos : ∀ y, 0 < T y) {L : ℝ} (hL : 0 ≤ L) (small : L*ν < 1)
    (slope : ∀ y z, T y - T z ≤ L*dist y z) (g : Chart u T)
    (overshoot : ∀ x y, x ≠ g.location y → Overshoot P T u (event (T y) x y)) :
    ∃ d : Development P, Greatest d ∧ d.dom = unionDom P ∧ below T ⊆ d.dom ∧
      EqOn d.sol u (below T) ∧ frontier d.dom ∩ roof T = range g.contact := by
  obtain ⟨f,_,_,sub,agree,exact_boundary⟩ := sharp_boundary sys cp safe hn speed hp
    compact buffer classicalSol base topPeriod fieldPeriod pos hL small slope g overshoot
  exact intrinsic_of_fixed_boundary sys H compat safe hn speed pos g f sub agree exact_boundary

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.intrinsic_of_fixed_boundary
#print axioms Cusp.FullBoundary.intrinsic_sharp_boundary
