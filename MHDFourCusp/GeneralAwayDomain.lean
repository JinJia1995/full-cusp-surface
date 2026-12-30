import MHDFourCusp.GeneralAwayJets

/-!
# Inclusion under a common admissible roof with finite order patch data
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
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
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

open FullBoundary (Problem Development Greatest)
open CartesianEnergy.FiniteLimit (along value lowerDomain)
variable {ρ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ i, Development (Cauchy.problem S (g₁ i))}
    {v : Development (Cauchy.problem S g₀)} {W₀ : Cauchy.Height}

theorem CapBase.include_order (hk : 2 ≤ k) (hs : k ≤ 11) (a : CapBase u β ε ρ G v)
    (top : Cauchy.Admissible W₀)
    (patch : ∀ z ∈ Cauchy.under W₀, lowered G (ε^50/2) (axis z) ≤ clock z →
      DiskPatch k u β (ρ/2) z) :
    ∀ z ∈ Cauchy.under W₀, ReachedAt k u β ρ v z := by
  let A := Cauchy.under W₀
  let f := fun i => (u i).sol
  let V := value f
  have full (z : Point) (hz : z ∈ A) (ht : 0 < clock z) : DiskLimit k u β (ρ/2) V z := by
    rcases lt_or_ge (clock z) (lowered G (ε^50/2) (axis z)) with live|late
    · exact (a.patches z ⟨ht.le,live⟩ ht |>.disk hs).limit hk
    exact (patch z hz late).limit hk
  have basic (z : Point) (hz : z ∈ A) :
      (∀ᶠ i in along, z ∈ (u i).dom) ∧ V z ∈ Metric.closedBall (background β) (ρ/2) ∧
      Tendsto (fun i => f i z) along (𝓝 (V z)) ∧ ContDiffWithinAt ℝ 1 V (world 2) z := by
    rcases (show 0 ≤ clock z from hz.1).eq_or_lt with e|ht
    · have mem : z ∈ lowerDomain G ε := ⟨e.le,e.symm.trans_lt (a.floor _)⟩
      obtain ⟨hit,safe,lim⟩ := a.early z mem
      exact ⟨Eventually.of_forall hit,safe,lim,a.regular.smooth _ mem⟩
    obtain ⟨hit,safe,reg,lim,_⟩ := full z hz ht
    exact ⟨hit,safe,lim,(reg.of_le (WithTop.coe_le_coe.mpr (ENat.coe_le_coe.mpr (show 1 ≤ k by omega)) : (1 : WithTop ℕ∞) ≤ (↑k : WithTop ℕ∞))).contDiffWithinAt⟩
  have periodic (i : Fin 2) (z : Point) : Cauchy.shift i z ∈ A ↔ z ∈ A := by
    simp only [A,Cauchy.under,mem_setOf_eq,Cauchy.shift_time,top.periodic]
  have range : MapsTo V A (Metric.ball (background β) ρ) :=
    fun z hz => Metric.closedBall_subset_ball (half_lt_self a.pos) (basic z hz).2.1
  have reg : Cauchy.Regular (Metric.ball (background β) ρ) g₀ W₀ V := by
    refine ⟨range,a.regular.trace,?_,fun z hz => (basic z hz).2.2.2,?_⟩
    · intro i z hz
      refine tendsto_nhds_unique (basic _ ((periodic i z).mpr hz)).2.2.1 ?_
      exact (basic z hz).2.2.1.congr' ((basic z hz).1.mono fun j hj => ((u j).shift i z hj).symm)
    intro z hz ht
    have press := a.hood.pressure (range hz)
    obtain ⟨hit,_,_,lim,der,_⟩ := full z hz ht
    exact (equations_iff press _ _).mp (FiniteLimit.equation_eventually (f := f) (u := V)
      press lim der (hit.mono fun i hi => (u i).solves z hi ht))
  let piece := Slab.enlarge a.wide (reg.development a.hood top)
  obtain ⟨incl,same⟩ := a.greatest piece
  intro z hz
  have eq : v.sol z = V z := same hz
  refine ⟨incl hz,by rw [eq]; exact (basic z hz).2.1,by rw [eq]; exact (basic z hz).2.2.1,?_⟩
  intro ht
  have germ : v.sol =ᶠ[𝓝 z] V := eventually_of_mem (piece.nhds_of_pos hz ht) fun _ hy => same hy
  exact (full z hz ht).congr germ

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CapBase.include_order
