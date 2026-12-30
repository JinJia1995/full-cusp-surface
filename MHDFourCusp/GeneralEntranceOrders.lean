import MHDFourCusp.GeneralEntranceScale

/-!
# Low and high error budgets on one and the same physical coordinate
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
local notation (name := entryOrders) "Σ₁" => Sample c i B J N k n

open FullBoundary (Development)
open PressureRows (Eigen)
variable {B₁ J₁ w₁ : ℝ} {N₁ k₁ n₁ : ℕ}

theorem unique_tip {b ε a t : ℝ} {d : Localization.Profile} {U : Profile}
    {x y : State} (hx : Tip c i b ε a t d U x) (hy : Tip c i b ε a t d U y) :
    x = y := by
  obtain ⟨_,_,x₀,_⟩ := hx.data
  obtain ⟨_,_,y₀,_⟩ := hy.data
  exact tendsto_nhds_unique x₀.value y₀.value

theorem lower_plateau (s : Σ₁) (hk : k₁ ≤ k) (hn : n₁ ≤ n) :
    Plateau k₁ n₁ s.ε c.W s.t s.x s.U s.V := by
  intro x hx
  obtain ⟨sm,word⟩ := s.ready.work x hx
  exact ⟨sm.of_le (by exact_mod_cast hk),fun α hα =>
    (word α (hα.trans hk)).trans (pow_le_pow_of_le_one s.pos.le s.unit hn)⟩

structure Order (s : Σ₁) (B₁ J₁ w₁ : ℝ) (N₁ k₁ n₁ : ℕ) : Prop where
  inlet : Inlet c i s.b s.ε w₁ s.r B₁ J₁ s.t s.a s.x s.d s.R s.U s.z N₁
  width : s.ρ < pressureWidth J₁ s.r
  accurate : Accurate B₁ J₁ s.ε s.ρ n₁
  first : 1 ≤ k₁
  words : k₁ ≤ k
  precision : n₁ ≤ n

def reduce (s : Σ₁) (h : s.Order B₁ J₁ w₁ N₁ k₁ n₁) : Sample c i B₁ J₁ N₁ k₁ n₁ :=
  ⟨s.b,s.ε,w₁,s.r,s.ρ,s.t,s.a,s.x,s.d,s.R,s.U,s.z,s.V,
    ⟨h.inlet,h.first,s.lower_plateau h.words h.precision,s.ready.short,
      ⟨s.ready.width.1,h.width⟩,h.accurate.toLevelCost⟩,h.accurate,s.smooth,
    s.u,s.l,s.θ,s.time,s.label⟩

theorem Attached.reduce {S : Set State} {g : Cauchy.Datum}
    {v : Development (Cauchy.problem S g)} {s : Sample c i B J N k n}
    (a : s.Attached v) (h : s.Order B₁ J₁ w₁ N₁ k₁ n₁) :
    (s.reduce h).Attached v := ⟨a.field,a.physical,a.inside⟩

theorem same_coordinate (s : Σ₁) (h : s.Order B₁ J₁ w₁ N₁ k₁ n₁) (e : Eigen) :
    (s.reduce h).chart e = s.chart e := rfl

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.unique_tip
#print axioms MHDFourCusp.MHD.General.Entry.Sample.lower_plateau
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.reduce
#print axioms MHDFourCusp.MHD.General.Entry.Sample.same_coordinate
