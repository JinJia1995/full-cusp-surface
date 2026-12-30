import MHDFourCusp.GeneralArrival
import MHDFourCusp.TiltedRestart27HighLimit

/-!
# Uniform bounds for space and time words of the actual developments
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}

theorem spatial_word (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) c G U (u i)) (hL : 0 ≤ L)
    (i : ℕ) (z : Point) (hz : z ∈ lowerDomain G ε) (ht : 0 < clock z)
    (l : List (Fin 3)) (hb : l.length+3 ≤ N) :
    ‖PressureWord.jet (l.map some) (u i).sol z‖ ≤ ε^q/2+L*(ε^(102*(N+1)))⁻¹ := by
  have hy : Buffered G ε (planeProj z) := below_closed hz
  have hs := ref.present _ hy
  have sm := (physical ref.regular hs).1
  have low := (arr i).comparison z hz ht l.length hb l.get
  rw [spaceJet,List.ofFn_get,JetEstimate.jet_sub ((arr i).smooth _ hz ht) sm] at low
  have add := norm_sub_le_norm_sub_add_norm_sub (PressureWord.jet (l.map some) (u i).sol z)
    (PressureWord.jet (l.map some) (planeLift U) z) 0
  simp only [sub_zero] at add
  refine add.trans (add_le_add low ?_)
  have hb' : (l.map some).length ≤ N+1 := by rw [List.length_map]; omega
  refine (jet_le_iterated _ sm).trans ((projected_norm _ ref.regular hs).trans
    (((ref.state _ hy).high _ hb').trans ?_))
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos ref.amplitude.1 _)
    (pow_le_pow_of_le_one ref.amplitude.1.le ref.amplitude.2.le (by omega))) hL

theorem uniform_jets (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) c G U (u i)) (hL : 0 ≤ L)
    (safe : Metric.closedBall (background β) c ⊆ Ω) (hN : 3 ≤ N) :
  ∃ H ≥ (0:ℝ), ∀ i z, z ∈ lowerDomain G ε → 0 < clock z →
      ∀ α : PressureWord.Word, α.length+3 ≤ N → ‖PressureWord.jet α (u i).sol z‖ ≤ H := by
  have hp := ref.amplitude.1
  let Y := {y : ℕ × Point // y.2 ∈ lowerDomain G ε ∧ 0 < clock y.2}
  let Q : Y → Point → State := fun y => (u y.1.1).sol
  let z : Y → Point := fun y => y.1.2
  have range (y : Y) : Q y (z y) ∈ Metric.closedBall (background β) c :=
    (arr _).range _ y.2.1
  have smooth (y : Y) : ContDiffAt ℝ ∞ (Q y) (z y) :=
    (arr _).smooth _ y.2.1 y.2.2
  have step_eq (y : Y) : step none (Q y) =ᶠ[𝓝 (z y)]
      fun v => -(∑ j : Fin 3, symbol j (Q y v) (step (some j) (Q y) v)) := by
    have inside := (arr y.1.1).inside y.2.1
    have pos : 0 < clock (z y) := y.2.2
    filter_upwards [(u y.1.1).nhds_of_pos inside pos,
      clock.continuous.continuousAt.eventually (lt_mem_nhds pos)] with v hv hpos
    apply eq_neg_of_add_eq_zero_left
    rw [Fin.sum_univ_succ,← add_assoc]
    exact (u y.1.1).solves v hv hpos
  have sp (α : PressureWord.Word) (ha : none ∉ α) (hn : α.length ≤ N-3) :
      PressureWord.Ordinary.Bound (fun y => PressureWord.jet α (Q y) (z y)) := by
    have repr (l : PressureWord.Word) (hl : none ∉ l) :
        ∃ β : List (Fin 3), β.map some = l := by
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons i l ih =>
        obtain ⟨β,hβ⟩ := ih (fun h => hl (List.mem_cons_of_mem i h))
        cases i with
        | none => exact (hl (List.mem_cons_self ..)).elim
        | some i => exact ⟨i::β,by simp [hβ]⟩
    obtain ⟨β,rfl⟩ := repr α ha
    rw [List.length_map] at hn
    exact ⟨_,by positivity,fun y =>
      spatial_word ref arr hL _ _ y.2.1 y.2.2 β (by omega)⟩
  obtain ⟨H,hH,upper⟩ := uniform_words (all (isCompact_closedBall (background β) c)
    range smooth symbol (fun j _ hu => symbol_smooth j (safe hu)) step_eq sp)
  exact ⟨H,hH,fun i v hv ht α hα => upper α (by omega) ⟨(i,v),hv,ht⟩⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.spatial_word
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_jets
