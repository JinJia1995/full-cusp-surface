import MHDFourCusp.TiltedCollarLocal
import MHDFourCusp.TiltedCollarSeam

/-!
# Transferring the solution of the microproblem to the greatest development

The domain inclusion and equality of germs hold in the positive-time
part by the past-complete flat attachment. At the entrance the old
solution is smooth; to identify its words, take one-sided limits in
the open overlap. No derivative of the pasted field of order above
one is taken at the seam.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullBoundary Set Filter Topology
open Cartesian (time spaceProj)
open Fiber (atLabel)
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {F v : Field}
  {m : ℕ} {s σ τ ε η A : ℝ} {x : Strip.Point 2}

structure Physical (u : Development P) (F : Field) (η : ℝ) : Prop where
  greatest : Greatest u
  domain : P.Ω = MHD.Ω
  normal : P.A = MHD.longitudinal
  side : P.D = MHD.transverse
  periods : ∀ j, P.period j = 2*Real.pi
  speed : ∀ r ∈ Metric.ball MHD.rest η, ∀ w ∈ P.B r, ‖w‖ ≤ 7/4
  agrees : ∀ p ∈ u.dom, F p = u.sol p

theorem reconstruct (p : Point) : atLabel (time 2 p) (spaceProj 2 p) = p := by
  funext j
  cases j <;> simp [atLabel,Divergence.dt,Cartesian.e,spaceProj,time]

def slab (F : Field) (s : ℝ) : Strip.Point 2 → State := F ∘ atLabel s

def Base (u : Development P) (F : Field) (s σ : ℝ) (x : Strip.Point 2) : Prop :=
  ∀ p : Point, time 2 p = s → ‖spaceProj 2 p-x‖ < σ/2 →
    p ∈ u.dom ∧ ContDiffAt ℝ ∞ F p ∧ ∀ᶠ w in 𝓝 p, SolvesAt F w

def Interior (u : Development P) (F : Field) (s r h ε A : ℝ) (m : ℕ)
    (x : Strip.Point 2) : Prop :=
  ∀ p : Point, s ≤ time 2 p → time 2 p-s ≤ h → ‖spaceProj 2 p-x‖ ≤ r →
    p ∈ u.dom ∧ ContDiffAt ℝ ∞ F p ∧ (∀ᶠ w in 𝓝 p, SolvesAt F w) ∧
    ∀ β : Word, β.length ≤ m → ‖jet β F p‖ ≤ A/ε^(8*β.length)

private theorem trace_word {p : Point} {b : ℝ} (hp : time 2 p = s) (hb : 0 < b)
    (hs : ContDiffAt ℝ ∞ F p) (hv : ContDiff ℝ ∞ v)
    (near : ∀ t, s < t → t-s < b → F =ᶠ[𝓝 (atLabel t (spaceProj 2 p))] v)
    (β : Word) : jet β F p = jet β v p := by
  let a := fun t => atLabel t (spaceProj 2 p)
  have cont : Continuous a := (continuous_id.smul continuous_const).add continuous_const
  have eq : a s = p := by rw [← hp]; exact reconstruct p
  have tend : Tendsto a (𝓝[>] s) (𝓝 p) := by
    simpa only [eq] using cont.continuousAt.continuousWithinAt
      (x := s) (s := Ioi s) |>.tendsto
  have hf := (jet_smooth hs β).continuousAt.tendsto.comp tend
  have hg := (jet_smooth (hv.contDiffAt (x := p)) β).continuousAt.tendsto.comp tend
  apply tendsto_nhds_unique hf
  apply hg.congr'
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right s hb)] with t ht
  exact (jet_congr (near t ht.1 (by linarith only [ht.2])) β).eq_of_nhds.symm

theorem LocalPatch.attach_in {h : ℝ} {W : Set State} (q : LocalPatch v (slab F s) s x σ τ ε η A m)
    (greatest : Greatest u) (domain : P.Ω ⊆ MHD.Ω) (normal : P.A = MHD.longitudinal)
    (side : P.D = MHD.transverse) (periods : ∀ j, P.period j = 2*Real.pi)
    (agrees : ∀ p ∈ u.dom, F p = u.sol p)
    (range : ∀ p, |time 2 p-s| < τ → |Cartesian.longitudinal 2 p-x 0| < σ → v p ∈ W)
    (sub : ∀ p, |time 2 p-s| < τ → |Cartesian.longitudinal 2 p-x 0| < σ → v p ∈ P.Ω)
    (speed : ∀ r ∈ W, ∀ w ∈ P.B r, ‖w‖ ≤ 7/4)
    (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ)
    (base : Base u F s σ x) (short : h < min (τ/2) (σ/16)) :
    Interior u F s (3*σ/8) h ε A m x ∧
    ∀ p, s ≤ time 2 p → time 2 p - s ≤ h → ‖spaceProj 2 p - x‖ ≤ 3*σ/8 →
      F p ∈ W := by
  have localPDE (p : Point) (ht : |time 2 p-s| < τ)
      (hl : |Cartesian.longitudinal 2 p-x 0| < σ) :
      v p ∈ P.Ω ∧ SolvesAt v p ∧ ∀ w ∈ P.B (v p), ‖w‖ ≤ 7/4 :=
    ⟨sub p ht hl,(q.patch p ht hl).2.1,speed _ (range p ht hl)⟩
  have trace (p : Point) (ht : time 2 p = s) (hz : ‖spaceProj 2 p-x‖ < σ/2) :
      p ∈ u.dom ∧ u.sol p = v p := by
    have inside := (base p ht hz).1
    refine ⟨inside,?_⟩
    rw [← agrees p inside,q.trace p ht hz,slab,Function.comp_apply,← ht,reconstruct]
  have hit := flat_attach_in greatest domain normal side periods hs hσ hτ
    (q.smooth.of_le (by simp)) q.periodic trace localPDE
  have germs (p : Point) (ht : s < time 2 p) (hd : time 2 p-s < min (τ/2) (σ/16))
      (hz : ‖spaceProj 2 p-x‖ ≤ 3*σ/8) : p ∈ u.dom ∧ F =ᶠ[𝓝 p] v := by
    obtain ⟨inside,agree⟩ := hit p ht hd hz
    have repr : F =ᶠ[𝓝 p] u.sol := by
      filter_upwards [u.nhds_of_pos inside (hs.trans ht)] with w hw using agrees w hw
    exact ⟨inside,repr.trans agree⟩
  have window (p : Point) (ht : s ≤ time 2 p) (hw : time 2 p - s ≤ h)
      (hz : ‖spaceProj 2 p - x‖ ≤ 3*σ/8) :
      |time 2 p-s| < τ ∧ |Cartesian.longitudinal 2 p-x 0| < σ := by
    have t : |time 2 p-s| < τ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht)]
      linarith only [hw,(lt_min_iff.mp short).1,hτ]
    have l : |Cartesian.longitudinal 2 p-x 0| < σ := by
      have b := norm_le_pi_norm (spaceProj 2 p-x) 0
      rw [Real.norm_eq_abs] at b
      exact b.trans_lt (hz.trans_lt (by linarith only [hσ]))
    exact ⟨t,l⟩
  constructor
  case right =>
    intro p ht hw hz
    obtain ⟨t,l⟩ := window p ht hw hz
    have eq : F p = v p := by
      rcases ht.eq_or_lt with eq | post
      · have hit₀ := trace p eq.symm (hz.trans_lt (by linarith only [hσ]))
        exact (agrees p hit₀.1).trans hit₀.2
      exact (germs p post (hw.trans_lt short) hz).2.eq_of_nhds
    rw [eq]
    exact range p t l
  intro p ht hw hz
  obtain ⟨t,l⟩ := window p ht hw hz
  have paid := (q.patch p t l).2.2
  rcases ht.eq_or_lt with eq | post
  · obtain ⟨inside,sm,sol⟩ := base p eq.symm (hz.trans_lt (by linarith only [hσ]))
    refine ⟨inside,sm,sol,?_⟩
    intro β hβ
    rw [trace_word eq.symm (show 0 < min (τ/2) (σ/16) by positivity) sm q.smooth
      (fun t ht' hd => (germs _ (by rwa [instant]) (by rwa [instant])
        (by rw [projected]; exact hz)).2) β]
    exact paid β hβ
  obtain ⟨inside,agree⟩ := germs p post (hw.trans_lt short) hz
  refine ⟨inside,q.smooth.contDiffAt.congr_of_eventuallyEq agree,?_,?_⟩
  · have tt : ∀ᶠ w in 𝓝 p, |time 2 w-s| < τ :=
      ((time 2).continuous.continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds t)
    have ll : ∀ᶠ w in 𝓝 p, |Cartesian.longitudinal 2 w-x 0| < σ :=
      ((Cartesian.longitudinal 2).continuous.continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds l)
    filter_upwards [tt,ll,agree.eventuallyEq_nhds] with w tw lw ew
    have ok := (q.patch w tw lw).2.1
    have sp : Divergence.spatial F w = Divergence.spatial v w := by
      funext i
      exact DFunLike.congr_fun (ew.fderiv_eq (𝕜 := ℝ)) _
    simpa only [SolvesAt,sp,ew.eq_of_nhds,ew.fderiv_eq (𝕜 := ℝ)] using ok
  · intro β hβ
    rw [(jet_congr agree β).eq_of_nhds]
    exact paid β hβ

theorem LocalPatch.attach_with_range {h : ℝ} (q : LocalPatch v (slab F s) s x σ τ ε η A m)
    (sys : Physical u F η) (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ)
    (base : Base u F s σ x) (short : h < min (τ/2) (σ/16)) :
    Interior u F s (3*σ/8) h ε A m x ∧
    ∀ p, s ≤ time 2 p → time 2 p - s ≤ h → ‖spaceProj 2 p - x‖ ≤ 3*σ/8 →
      F p ∈ Metric.ball MHD.rest η :=
  q.attach_in sys.greatest sys.domain.le sys.normal sys.side sys.periods sys.agrees
    (fun p ht hl => (q.patch p ht hl).1)
    (by
      intro p ht hl
      rw [sys.domain]
      exact (q.patch p ht hl).2.1.1) sys.speed hs hσ hτ base short

theorem LocalPatch.attach {h : ℝ} (q : LocalPatch v (slab F s) s x σ τ ε η A m)
    (sys : Physical u F η) (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ)
    (base : Base u F s σ x) (short : h < min (τ/2) (σ/16)) :
    Interior u F s (3*σ/8) h ε A m x := by
  exact (q.attach_with_range sys hs hσ hτ base short).1

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.LocalPatch.attach
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.LocalPatch.attach_with_range
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.LocalPatch.attach_in
