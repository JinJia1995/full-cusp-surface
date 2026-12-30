import MHDFourCusp.GeneralEntranceResidual

/-!
# Uniform ε³ bounds on the actual pressure remainder
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryResidualWords) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen)
open Pressure (normalized)

structure BranchOn (i : Family) (e : Eigen) (K : Set Args) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  smooth : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w
  flat : ∀ u, (u,0) ∈ K → ∀ᶠ v in 𝓝 u, e.vector (v,0) = normalized i v (coord p)

def Both (s : Σ₁) (K : Set Args) : Prop :=
  s.tiltedArgs s.target ∈ K ∧ s.planarArgs s.target ∈ K

variable {S : Type} {σ : S → Sample c i B J N k n} {K : Set Args} {e : Eigen} {a j : ℕ}

theorem weak_return (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n) (hJ : 1 < J) :
    SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^3)⁻¹ • s.oldMinor y) :=
  transfer (by omega) (by omega) hn hJ (by omega) (shorter minor_words hN)

theorem excess_scaled (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 51*(j+1)+(a+1) ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) (h : ∀ s, (σ s).Both K) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^(a+1))⁻¹ • ((σ s).thickness y)⁻¹ • (σ s).residualError e y) := by
  refine after_division hk hN (by omega) hJ h₂ ?_
  rw [← Nat.add_assoc]
  exact residual_scaled hk hN (by omega) hJ h₂ he.compact he.convex he.smooth
    (fun s => (h s).1) (fun s => (h s).2)

/-- The contribution of the three-dimensional perturbation after division
is measured against the weak waves on the *same* pressure label. -/
theorem remainder_difference (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 51*(j+1)+(a+1) ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) (h : ∀ s, (σ s).Both K) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^(a+1))⁻¹ • (((σ s).chart e).V y - (σ s).oldMinor y)) := by
  apply (excess_scaled hk hN hn hJ h₂ he h).germ
  intro s
  filter_upwards [(σ s).residual_identity h₂ (he.flat _ (h s).2)] with y hy
  rw [hy,add_sub_cancel_left]

/-- A bound on all ordered mixed derivatives of the actual V, including
time derivatives and the value, in the natural weak-wave units. -/
theorem V_cubic (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 51*(j+1)+3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) (h : ∀ s, (σ s).Both K) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^3)⁻¹ • ((σ s).chart e).V y) := by
  have weak := resample (weak_return hk hN (by omega) hJ) σ
  apply ((remainder_difference (a := 2) hk hN hn hJ h₂ he h).add weak).germ
  intro s
  filter_upwards with y
  simp only [Function.comp_apply,← smul_add,sub_add_cancel]

theorem V_scaled (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 51*(j+1)+3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) (h : ∀ s, (σ s).Both K)
    (ha : a ≤ 3) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^a)⁻¹ • ((σ s).chart e).V y) :=
  lower_power (fun s => (σ s).pos) (fun s => (σ s).unit) ha (V_cubic hk hN hn hJ h₂ he h)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.weak_return
#print axioms MHDFourCusp.MHD.General.Entry.Sample.excess_scaled
#print axioms MHDFourCusp.MHD.General.Entry.Sample.remainder_difference
#print axioms MHDFourCusp.MHD.General.Entry.Sample.V_cubic
#print axioms MHDFourCusp.MHD.General.Entry.Sample.V_scaled
