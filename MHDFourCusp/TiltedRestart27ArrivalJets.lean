import MHDFourCusp.RegularTheorem
import MHDFourCusp.CollarAllJets
import MHDFourCusp.TiltedChartJetBound

/-!
# Spacetime jets on the common roof of actual approximating developments

At fixed amplitude, the full physical spacetime derivatives have
uniform bounds across every smoothing scale. The spatial estimates
are exactly those of Arrival, and each time derivative is recovered
from the MHD symbols without changing the total derivative order.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open PressureWord (jet step)
open PressureWord.Ordinary (all uniform_words)
open PressureWord.Top.Joint.Fiber (iterated_norm_of_cartesian_words)
open scoped ContDiff
variable {T : ℝ → ℝ} {ε D r B m L F c : ℝ} {n N p q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : ℕ → Space → State} {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}

abbrev lowerDomain (T : ℝ → ℝ) (ε : ℝ) :=
  openRoof (lowered T (ε^50/2))

theorem state_range_regular (hp : 0 < ε)
    (hc : ε^q/2+L*ε ≤ c) (ref : Reference N ε B m L n T U τ x) (hN : 3 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (i : ℕ) (z : Point) (hz : z ∈ lowerDomain T ε) (ht : 0 < clock z) :
    (d i).sol z ∈ Metric.closedBall rest c := by
  have hy : PlaneFlow.Below (lowered T (ε^50/2)) (planeProj z) := hz
  have hr : ‖planeLift U z-rest‖ ≤ L*ε := ref.state _ (interior_point hp hy)
  have he := (arr i).small z hz ht 0 hN (fun _ => 0)
  rw [spaceJet_zero,Pi.sub_apply] at he
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (planeLift U z) _).trans
    ((add_le_add he hr).trans hc)

theorem spatial_estimate_regular (hp : 0 < ε) (v : Regular T U ε)
    (he : ε ≤ 1) (hL : 0 ≤ L) (ref : Reference N ε B m L n T U τ x)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (i : ℕ) (z : Point) (hz : z ∈ lowerDomain T ε) (ht : 0 < clock z)
    (β : List (Fin 3)) (hb : β.length+3 ≤ N) :
    ‖jet (β.map some) (d i).sol z‖ ≤ ε^q/2+L*(ε^(102*(N+1)))⁻¹ := by
  have hy : PlaneFlow.Below (lowered T (ε^50/2)) (planeProj z) := hz
  have hs := interior_point hp hy
  have smooth := (extracted v hs).1
  have low := (arr i).small z hz ht β.length hb β.get
  rw [spaceJet,List.ofFn_get,JetEstimate.jet_sub ((arr i).regular _ hz ht) smooth] at low
  have add := norm_sub_le_norm_sub_add_norm_sub (jet (β.map some) (d i).sol z)
    (jet (β.map some) (planeLift U) z) 0
  simp only [sub_zero] at add
  refine add.trans (add_le_add low ?_)
  have hb' : (β.map some).length ≤ N+1 := by rw [List.length_map]; omega
  refine (jet_le_iterated _ smooth).trans ((planeLift_le_iterated _ v hs).trans
    ((ref.derivatives _ le_rfl _ hy _ hb').trans ?_))
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos hp _) (pow_le_pow_of_le_one hp.le he (by omega))) hL

theorem arrival_words_regular (hp : 0 < ε) (v : Regular T U ε)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 3 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i)) :
    ∃ H ≥ (0:ℝ), ∀ i z, z ∈ lowerDomain T ε → 0 < clock z →
      ∀ α : PressureWord.Word, α.length+3 ≤ N → ‖jet α (d i).sol z‖ ≤ H := by
  let S := {y : ℕ × Point // y.2 ∈ lowerDomain T ε ∧ 0 < clock y.2}
  let Q : S → Point → State := fun y => (d y.1.1).sol
  let z : S → Point := fun y => y.1.2
  have range (y : S) : Q y (z y) ∈ Metric.closedBall rest c :=
    state_range_regular hp hc ref hN arr _ _ y.2.1 y.2.2
  have smooth (y : S) : ContDiffAt ℝ ∞ (Q y) (z y) :=
    (arr _).regular _ y.2.1 y.2.2
  have step_eq (y : S) : step none (Q y) =ᶠ[𝓝 (z y)]
      fun v => -(∑ j : Fin 3, symbol j (Q y v) (step (some j) (Q y) v)) := by
    have inside := (arr y.1.1).inside y.2.1
    have pos : 0 < clock (z y) := y.2.2
    filter_upwards [(d y.1.1).nhds_of_pos inside pos,
      clock.continuous.continuousAt.eventually (lt_mem_nhds pos)] with v hv hpos
    apply eq_neg_of_add_eq_zero_left
    rw [Fin.sum_univ_succ,← add_assoc]
    exact (d y.1.1).solves v hv hpos
  have sp (α : PressureWord.Word) (ha : none ∉ α) (hn : α.length ≤ N-3) :
      PressureWord.Ordinary.Bound (fun y => jet α (Q y) (z y)) := by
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
      spatial_estimate_regular hp v he hL ref arr _ _ y.2.1 y.2.2 β (by omega)⟩
  obtain ⟨H,hH,upper⟩ := uniform_words (all (isCompact_closedBall rest c)
    range smooth symbol (fun j _ hu => symbol_smooth j (ball.safe _ hu).1) step_eq sp)
  exact ⟨H,hH,fun i v hv ht α hα => upper α (by omega) ⟨(i,v),hv,ht⟩⟩

theorem state_range (h : Ready ε 1 D r C T U τ a x)
    (hc : ε^q/2+L*ε ≤ c) (ref : Reference N ε B m L n T U τ x) (hN : 3 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (i : ℕ) (z : Point) (hz : z ∈ lowerDomain T ε) (ht : 0 < clock z) :
    (d i).sol z ∈ Metric.closedBall rest c :=
  state_range_regular h.formation.endpoints.separation.positive hc ref hN arr i z hz ht

theorem spatial_estimate (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (hL : 0 ≤ L) (ref : Reference N ε B m L n T U τ x)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (i : ℕ) (z : Point) (hz : z ∈ lowerDomain T ε) (ht : 0 < clock z)
    (β : List (Fin 3)) (hb : β.length+3 ≤ N) :
    ‖jet (β.map some) (d i).sol z‖ ≤ ε^q/2+L*(ε^(102*(N+1)))⁻¹ :=
  spatial_estimate_regular h.formation.endpoints.separation.positive h.formation.regular
    he hL ref arr i z hz ht β hb

theorem arrival_words (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 3 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i)) :
    ∃ H ≥ (0:ℝ), ∀ i z, z ∈ lowerDomain T ε → 0 < clock z →
      ∀ α : PressureWord.Word, α.length+3 ≤ N → ‖jet α (d i).sol z‖ ≤ H :=
  arrival_words_regular h.formation.endpoints.separation.positive h.formation.regular
    he ball hc hL ref hN arr

theorem derivative_bounds (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 5 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i)) :
    ∃ H ≥ (0:ℝ), ∀ i z, z ∈ lowerDomain T ε → 0 < clock z →
      ‖(d i).sol z‖ ≤ H ∧ ‖fderiv ℝ (d i).sol z‖ ≤ H ∧
      ‖fderiv ℝ (fderiv ℝ (d i).sol) z‖ ≤ H := by
  obtain ⟨H,hH,hb⟩ := arrival_words h he ball hc hL ref (by omega) arr
  refine ⟨16*H,by positivity,?_⟩
  intro i z hz ht
  have sm := (arr i).regular z hz ht
  have aux (k : ℕ) (hk : k ≤ 2) :=
    iterated_norm_of_cartesian_words hH sm k (fun β he => hb i z hz ht β (by omega))
  have h₁ := aux 1 (by decide)
  have h₂ := aux 2 (by decide)
  rw [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] at h₁
  rw [← norm_iteratedFDeriv_fderiv (n := 1),← norm_iteratedFDeriv_fderiv (n := 0),
    norm_iteratedFDeriv_zero] at h₂
  have h₀ : ‖(d i).sol z‖ ≤ H := hb i z hz ht [] (by simp; omega)
  exact ⟨h₀.trans (by linarith),h₁.trans (by linarith),h₂.trans (by linarith)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.arrival_words
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.derivative_bounds
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.arrival_words_regular
