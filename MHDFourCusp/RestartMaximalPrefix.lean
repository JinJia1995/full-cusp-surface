import MHDFourCusp.RestartStabilizedGraph

/-! The set of reachable endpoints is defined by all matching
periodic charts, before any right endpoint is selected. Pasting
a cofinal sequence then gives one chart on every strictly shorter
physical prefix. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.CartesianEnergy (perturbedProblem)
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped Topology

structure MatchingEntrance (B : Box) (f g : PressureRows.Chart) : Prop where
  face : MatchesFace B f B g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch : g.e = f.e

structure CauchyPrefixStage {ε : ℝ} {ξ : PressureEnergy.Space → State}
    (u : Development (perturbedProblem ε ξ)) (B : Box) (f : PressureRows.Chart) (s : ℝ) where
  g : PressureRows.Chart
  field : g.u = physical u
  matchEntry : MatchingEntrance B f g
  prefix_mem : s ∈ physicalPrefixes (perturbedProblem ε ξ) B g

def reachedTimes {ε : ℝ} {ξ : PressureEnergy.Space → State}
    (u : Development (perturbedProblem ε ξ)) (B : Box) (f : PressureRows.Chart) : Set ℝ :=
  {s | Nonempty (CauchyPrefixStage u B f s)}

namespace CauchyPrefixStage

variable {ε : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {B : Box} {f : PressureRows.Chart} {s t : ℝ}

theorem periodic_position (g : CauchyPrefixStage u B f s) (j : Fin 2) :
    Function.Periodic g.g.Φ (B.shift j) := by
  obtain ⟨hs,h,_⟩ := g.prefix_mem
  exact h.coordinate j

theorem periodic_field (g : CauchyPrefixStage u B f s) (j : Fin 2) :
    Function.Periodic g.g.u (B.shift j) := by
  obtain ⟨hs,h,_⟩ := g.prefix_mem
  exact h.solution j

def restrict (g : CauchyPrefixStage u B f t) (hs : s ∈ Icc B.start t) :
    CauchyPrefixStage u B f s :=
  ⟨g.g,g.field,g.matchEntry,physical_previous g.prefix_mem hs⟩

def paste (hU : Greatest u) (hB : 0 < B.start) (ha : B.start < s) (hst : s ≤ t)
    (g : CauchyPrefixStage u B f s) (g' : CauchyPrefixStage u B f t) :
    CauchyPrefixStage u B f t := by
  let k := timePaste s g.g g'.g
  have hu : g.g.u = g'.g.u := g.field.trans g'.field.symm
  have he : g.g.e = g'.g.e := g.matchEntry.branch.trans g'.matchEntry.branch.symm
  have hpos : ∀ z ∈ Icc B.lo B.hi, g.g.Φ (event B.start z) = g'.g.Φ (event B.start z) :=
    fun z hz => ((g.matchEntry.position z hz).trans (g'.matchEntry.position z hz).symm).self_of_nhds
  have hp : t ∈ physicalPrefixes (perturbedProblem ε ξ) B k :=
    physical_prefix_timePaste hU g.prefix_mem g'.prefix_mem hB ha.le le_rfl hst hu he hpos
  refine ⟨k,g.field,?_,hp⟩
  have hgm (z : PressureEnergy.Space) : SameChartGerm g.g k (event B.start z) :=
    ⟨rfl,timePaste_left_germ _ _ (by rwa [space_event,FullAtlas.time_event]),EventuallyEq.rfl⟩
  obtain ⟨ht,strip,_⟩ := g.prefix_mem
  exact ⟨⟨rfl,rfl,fun z hz =>
    ((hgm z).state (strip.smooth _ (left_mem_Icc.mpr ht) _ hz)).trans (g.matchEntry.face.state_germ z hz)⟩,
    fun z hz => (hgm z).position.trans (g.matchEntry.position z hz),
    g.matchEntry.branch⟩

end CauchyPrefixStage

theorem chart_on_all_shorter_prefixes {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} (hU : Greatest u)
    {B : Box} {f : PressureRows.Chart} (hB : 0 < B.start)
    (hNonempty : (reachedTimes u B f).Nonempty)
    (hBound : BddAbove (reachedTimes u B f))
    (hGap : B.start < sSup (reachedTimes u B f)) :
    ∃ g : PressureRows.Chart, g.u = physical u ∧ MatchingEntrance B f g ∧
      (∀ j, Function.Periodic g.u (B.shift j)) ∧
      (∀ j, Function.Periodic g.Φ (B.shift j)) ∧
      ∀ s ∈ Ico B.start (sSup (reachedTimes u B f)),
        s ∈ physicalPrefixes (perturbedProblem ε ξ) B g := by
  classical
  let T := sSup (reachedTimes u B f)
  obtain ⟨σ,hσ,hσmem,hlim⟩ := exists_seq_strictMono_tendsto' hGap
  have get (n : ℕ) : Nonempty (CauchyPrefixStage u B f (σ n)) := by
    obtain ⟨s,hs,hs'⟩ := exists_lt_of_lt_csSup hNonempty (hσmem n).2
    obtain ⟨g⟩ := hs
    exact ⟨g.restrict ⟨(hσmem n).1.le,hs'.le⟩⟩
  let src (n : ℕ) : CauchyPrefixStage u B f (σ n) := Classical.choice (get n)
  let next (n : ℕ) (g : CauchyPrefixStage u B f (σ n)) :
      CauchyPrefixStage u B f (σ (n+1)) :=
    g.paste hU hB (hσmem n).1 (hσ.monotone (Nat.le_succ n)) (src (n+1))
  let seq : ∀ n, CauchyPrefixStage u B f (σ n) := Nat.rec (src 0) next
  let φ (n : ℕ) := (seq n).g.Φ
  have hstep (n : ℕ) (p : Point) (hp : Cartesian.time 2 p ≤ σ n) :
      φ (n+1) p = φ n p := timePaste_left _ _ hp
  let g : PressureRows.Chart := ⟨physical u,stablePosition σ φ (fun _ => 0),f.e⟩
  have hP (j : Fin 2) : Function.Periodic g.u (B.shift j) := by
    have hh := (seq 0).periodic_field j
    rw [(seq 0).field] at hh
    exact hh
  have hΦ (j : Fin 2) : Function.Periodic g.Φ (B.shift j) :=
    stablePosition_periodic j (fun n => (seq n).periodic_position j) (fun _ => rfl)
  have hG (n : ℕ) (s : ℝ) (hs : s < σ n) (z : PressureEnergy.Space) :
      SameChartGerm (seq n).g g (event s z) := by
    refine ⟨(seq n).matchEntry.branch.symm,stablePosition_germ hσ.monotone hstep ?_,?_⟩
    · rwa [space_event,FullAtlas.time_event]
    · change physical u =ᶠ[𝓝 ((seq n).g.graph (event s z))] (seq n).g.u
      rw [(seq n).field]
  have hE (z : PressureEnergy.Space) := hG 0 B.start (hσmem 0).1 z
  obtain ⟨ht₀,strip₀,_⟩ := (seq 0).prefix_mem
  have hMatch : MatchingEntrance B f g :=
    ⟨⟨rfl,rfl,fun z hz => ((hE z).state (strip₀.smooth _ (left_mem_Icc.mpr ht₀) _ hz)).trans
      ((seq 0).matchEntry.face.state_germ z hz)⟩,
     fun z hz => (hE z).position.trans ((seq 0).matchEntry.position z hz),rfl⟩
  refine ⟨g,rfl,hMatch,hP,hΦ,?_⟩
  intro s hs
  obtain ⟨n,hn⟩ := (hlim.eventually (Ioi_mem_nhds hs.2)).exists
  have hp := physical_previous (seq n).prefix_mem ⟨hs.1,hn.le⟩
  exact physical_prefix_from_germs hp (fun t ht z _ => hG n t (ht.2.trans_lt hn) z) hP hΦ


end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.chart_on_all_shorter_prefixes
