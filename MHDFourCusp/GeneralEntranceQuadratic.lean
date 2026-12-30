import MHDFourCusp.GeneralEntranceShape

/-!
# The actual quadratic pressure spacing and the ε⁵¹ entrance scale
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}


variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.quadratic (he : ε ≤ 1) (hq : q ∈ opening J r t) (short : t-q.1 ≤ 1) :
    let m := ε*(t-q.1)+q.2^2
    m / quadraticCost B J ≤ planeGap i b ε a r d U z q ∧
    planeGap i b ε a r d U z q ≤ quadraticCost B J*m := by
  intro m
  let L := originalLabel i b ε a r d U z q-a
  let A := ε*(t-q.1)+L^2
  let K := 1+2*(movement B J)^2
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨h.band.amplitude,he⟩
  have hs : t-q.1 ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hq.1.2,short⟩
  have pressure : m ≤ K*A := compare_square he' hs (h.pressure_distance hq)
  have label : A ≤ K*m := compare_square he' hs (h.original_distance hq)
  have bounds : A/(8*J^2) ≤ planeGap i b ε a r d U z q ∧
      planeGap i b ε a r d U z q ≤ 8*J^2*A := h.before_change hq
  have hj := zero_lt_one.trans h.cost.one
  have hp : 0 < K := by unfold K; positivity
  constructor
  · apply le_trans _ bounds.1
    rw [quadraticCost,mul_comm (8*J^2),← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by rwa [mul_comm])) (by positivity)
  · apply bounds.2.trans
    exact (mul_le_mul_of_nonneg_left label (by positivity : 0 ≤ 8*J^2)).trans_eq (mul_assoc _ _ _).symm

theorem Inlet.initial (he : ε ≤ 1) (hm : |m| < pressureWidth J r) :
    let q := (t-ε^50,m)
    (ε^51+m^2) / quadraticCost B J ≤ planeGap i b ε a r d U z q ∧
    planeGap i b ε a r d U z q ≤ quadraticCost B J*(ε^51+m^2) := by
  intro q
  have time : t-q.1 = ε^50 := sub_sub_cancel _ _
  have live : q ∈ opening J r t :=
    ⟨⟨sub_lt_sub_left h.room _,sub_lt_self _ (pow_pos h.band.amplitude _)⟩,hm⟩
  have result := h.quadratic he live (time.trans_le (pow_le_one₀ h.band.amplitude.le he))
  dsimp only at result
  rw [time,← pow_succ'] at result
  exact result

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Inlet.quadratic
#print axioms MHDFourCusp.MHD.General.Inlet.initial
