import MHDFourCusp.EntranceNormalCompactClock
import MHDFourCusp.EntranceEndpointClockBound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart)
open scoped ContDiff

/-- Add the two strong geometric slots to the previously recovered
normal state. The coefficient column uses the physical amplitude
unit, so it does not divide either geometric slot by ε. -/
theorem entrance_spatial_normal_full_budget
    (q : Chart) (F : Point → Point) (x : Point) (α : Word) (i : Index)
    (N : ℕ) (m ε C : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hi : i ∈ α) (hN : α.length = N) :
    let β := normalIndex :: α.erase i
    let S := pulledScaledSize q F ε N m x
    let w := pulledStateJet q F β x
    m ^ (power α+3/10)*‖w.2.2‖ ≤ C*S →
    m ^ (power α+3/10)*‖inputUnits ε w‖ ≤ max 1 C * S := by
  intro β S w hw
  let r := m ^ (power α+3/10)
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length ≤ N := by
    change (normalIndex :: α.erase i).length ≤ N
    simpa only [List.length_cons,(Recovery.removed hi hN).1] using (le_rfl : N ≤ N)
  have hs : power β ≤ power α + 3/10 := shift_le hi normalIndex
  have hgp := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ hβ hβN).1
  change m ^ power β * ‖SmallDensity.scaled ε w -
    Frame.πH (Fin 2) State (SmallDensity.scaled ε w)‖ ≤ S at hgp
  rw [Frame.complement] at hgp
  have hGeom : ‖(ε • w.1,ε • w.2.1,(0:H))‖ ≤
      ‖(w.1,ε • w.2.1,(0:H))‖ := by
    simp only [Prod.norm_def]
    apply max_le_max _ le_rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_of_le_one_left (norm_nonneg _) he₁
  have hg : r*‖(ε • w.1,ε • w.2.1,(0:H))‖ ≤ S :=
    (mul_le_mul_of_nonneg_left hGeom hr).trans
      (weaken hm (hmin.trans hJ) hs (norm_nonneg _) hgp)
  have h01 : S ≤ max 1 C * S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 C) hS
  have hC : C*S ≤ max 1 C * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS
  change r*‖inputUnits ε w‖ ≤ _
  rw [inputUnits_apply,Prod.norm_def,mul_max_of_nonneg _ _ hr,max_le_iff]
  have hg₀ : r * ‖ε • w.1‖ ≤ S :=
    (mul_le_mul_of_nonneg_left (norm_fst_le (ε • w.1,ε • w.2.1,(0:H))) hr).trans hg
  have hg₁ : r * ‖ε • w.2.1‖ ≤ S :=
    (mul_le_mul_of_nonneg_left ((norm_fst_le (ε • w.2.1,(0:H))).trans
      (norm_snd_le (ε • w.1,ε • w.2.1,(0:H)))) hr).trans hg
  refine ⟨hg₀.trans h01,?_⟩
  rw [Prod.norm_def,mul_max_of_nonneg _ _ hr,max_le_iff]
  exact ⟨hg₁.trans h01,hw.trans hC⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_spatial_normal_full_budget
