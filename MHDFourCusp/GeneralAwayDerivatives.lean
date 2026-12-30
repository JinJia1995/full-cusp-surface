import MHDFourCusp.GeneralReferencePoint

/-!
# Pointwise recovery at separation ε¹⁸ with a cost of ε^(−36k) at order k
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology RegularCost PlaneEquations
open PlaneRays (Background X α)
open PlaneFlow (Below)
open Interaction (graph)
open Wall (mhd spatial)
open scoped ContDiff

variable {b ε B C : ℝ} {K : Set State} {U : PlaneRays.Profile} {N : ℕ}
  {T : ℝ → ℝ} {t : Family → ℝ} {i : Family} {z : Point}

def AwayControl (N : ℕ) (ε C : ℝ) (U : PlaneRays.Profile) (z : Point) :=
  Entry.All U N z (C*ε) ∨ ∃ i,
    ε^18 ≤ Bootstrap.J (X U) (α U) i z ∧
    Mixed.Bounds i U (X U i) (Bootstrap.q (α U) i z) N 3 C ε

theorem away_derivatives (N : ℕ) (compact : IsCompact K) (zone : K ⊆ oblique)
    (hC : 0 < C) :
    ∃ H > (0:ℝ), ∀ {T : ℝ → ℝ} {U b ε z}, ε ∈ Ioc (0:ℝ) 1 →
      Background T U b K → Below T z → AwayControl N ε C U z →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ H*(ε^(36*k))⁻¹ := by
  obtain ⟨D,hd,charge⟩ := PowerRecovery.Chart.uniform N hC.le (show (0:ℝ)<1 by norm_num)
  obtain ⟨H,hH,get⟩ := PowerRecovery.recover N compact zone (add_nonneg hC.le hd)
  refine ⟨H+1,by positivity,?_⟩
  intro T U b ε z he bg hz cost k hk
  have eq : ε^(36*k) = ((ε^18)^2)^k := by rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
  rw [eq]
  have pos := pow_pos he.1 18
  have sm := pow_le_one₀ he.1.le he.2 (n := 18)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inv_nonneg.mpr (pow_pos (sq_pos_of_pos pos) _).le))
  apply get U z _ pos sm (Entry.regular bg hz) (bg.states _ hz) _ k hk
  intro j m hm
  have one : 1 ≤ ((ε^18)⁻¹)^(2*m+1) := one_le_pow₀ (one_le_inv₀ pos |>.mpr sm)
  rcases cost with all | ⟨i,gap,mix⟩
  · exact (all j m hm).trans ((mul_le_of_le_one_right hC.le he.2).trans
      ((le_add_of_nonneg_right hd).trans (le_mul_of_one_le_right (add_nonneg hC.le hd) one)))
  let q := Bootstrap.q (α U) i z
  have heq : graph (X U i) q = z := bg.event_end i hz
  have reg : Wall.Regular mhd U (graph (X U i) q) := heq.symm ▸ Entry.regular bg hz
  have hx : Mixed.Local (X U i) q :=
    ((bg.velocity i).travel hz).near.mono fun _ hv => hv.smooth
  let s : PowerRecovery.Chart N C 1 :=
    ⟨ε^18,pos,sm,i,U,X U i,q,ε,3,he.1.le,he.2,hx,reg,by simpa using gap,mix⟩
  have hb := charge s j m hm
  change |spatial mhd j m U (graph (X U i) q)| ≤ D*((ε^18)⁻¹)^(2*m+1) at hb
  rw [heq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (zero_le_one.trans one))

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.away_derivatives
