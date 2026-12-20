import EarlyBound
import InitialMass

/-!
# Reaching the entrance time by local continuation

A local step is available while the state stays within half the
reference margin and the spatial mass is at most η². We choose the
initial tolerance so that the mass estimate and spatial embedding
give both bounds at the end of each prefix. The comparison starts
from the same trace on every prefix, so its growth factor is used
just once. A finite number of steps then covers the slab.
-/
namespace Cusp.Reg.Region
open Entry Strip Set
open scoped ContDiff

variable {D : Type*} {κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} (R : Region e t o L E k N B)

/-- Cauchy data and boundary conditions on a prefix of the fixed cell. -/
structure Step (j : Fin (n+1)) (V f : D → E) (s : ℝ) (U : D → E) : Prop where
  smooth : ContDiff ℝ ∞ U
  solves : ∀ τ ∈ Icc R.start s, ∀ z,
    Solves e t R.dir R.C U (liftCell R.lo R.up o L τ z)
  trace : ∀ z ∈ Icc R.lo R.up, U (o R.start + L z) = f (o R.start + L z)
  sides : Cone.Transverse R.lo R.up o L j R.start s U U
  faces : ∀ τ ∈ Icc R.start s, Faces (liftCell R.lo R.up o L τ) U V

variable [DecidableEq κ] [Fintype κ]

/-- The tolerance η is fixed before choosing the datum. The step size
may depend on the datum. Each prefix has the same initial trace. -/
def EarlyFlow (j : Fin (n+1)) (V : D → E) (η : ℝ) (f : D → E) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ (∃ U, R.Step j V f R.start U) ∧
    ∀ s ∈ Icc R.start R.stop, ∀ U, R.Step j V f s U →
      (∀ z, U (liftCell R.lo R.up o L s z) ∈
        Metric.closedBall (V (liftCell R.lo R.up o L s z)) (R.gap/2)) →
      mass e t N R.lo R.up o L U V s ≤ η^2 →
      ∃ U', R.Step j V f (min R.stop (s+ρ)) U'

variable [CompleteSpace E] {g V : D → E}

set_option maxHeartbeats 2000000 in
theorem early_solution (j : Fin (n+1)) (ref : R.Cauchy g V) (room : R.Reference V)
    (per : Cone.Transverse R.lo R.up o L j R.start R.stop V V)
    (span : ∀ i, i ≠ t → ∃ w, L w = e i) (hg : ContDiff ℝ ∞ g) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : D → E, ContDiff ℝ ∞ f → R.EarlyFlow j V η f →
      mass e t N R.lo R.up o L f g R.start ≤ δ^2 →
      ∃ U, R.Cauchy f U ∧ Live R j U V := by
  obtain ⟨G,ε,hG,hε,compare⟩ := R.sys.prefix_comparison R.chart R.order R.times R.pos
  obtain ⟨A,hA,embed⟩ := low_uniform (E := E) R.chart.widths L e t R.dir
    R.sys.spatial R.chart.normal R.order
  let μ := min η ((R.gap/2)/(1+A))
  have hμ : 0 < μ := lt_min hη (div_pos (half_pos R.pos) (by positivity))
  have pointwise : A*μ ≤ R.gap/2 := by
    have bound := (le_div_iff₀ (by positivity : 0 < 1+A)).mp
      (show μ ≤ (R.gap/2)/(1+A) from min_le_right _ _)
    rw [mul_comm A]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hμ.le).trans bound
  obtain ⟨δ,hδ,size⟩ := shrink_small hG hε hμ
  have bounds : δ^2 ≤ ε ∧ G*δ^2 ≤ μ^2 := by
    simpa using size 1 δ zero_le_one le_rfl hδ.le le_rfl
  refine ⟨δ,hδ,?_⟩
  intro f hf flow small
  obtain ⟨ρ,hρ,initial,extend⟩ := flow
  have advance (s : ℝ) (hs : s ∈ Icc R.start R.stop) (U : D → E)
      (sol : R.Step j V f s U) : ∃ U', R.Step j V f (min R.stop (s+ρ)) U' := by
    have sub : Icc R.start s ⊆ Icc R.start R.stop := Icc_subset_Icc_right hs.2
    have actual : (R.withStop s hs.1).Cauchy f U := ⟨sol.smooth,sol.solves,sol.trace⟩
    have plane : (R.withStop s hs.1).Cauchy g V :=
      ⟨ref.smooth,fun τ hτ => ref.solves τ (sub hτ),ref.trace⟩
    have init : mass e t N R.lo R.up o L U V R.start ≤ δ^2 :=
      (actual.mass_eq plane span hf hg).le.trans small
    have reg : R.sys.Regular R.lo R.up o L R.start s R.gap U V :=
      ⟨sol.smooth,ref.smooth,sol.solves,plane.solves,sol.faces,
        fun τ hτ => room.margin τ (sub hτ),fun τ hτ => room.ref τ (sub hτ)⟩
    have growth := (compare U V s hs reg (init.trans bounds.1) s ⟨hs.1,le_rfl⟩).1
    have bound : mass e t N R.lo R.up o L U V s ≤ μ^2 :=
      growth.trans ((mul_le_mul_of_nonneg_left init hG.le).trans bounds.2)
    have rt := (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq hμ.le)
    refine extend s hs U sol ?_ (bound.trans (pow_le_pow_left₀ hμ.le (min_le_left _ _) 2))
    intro z
    rw [Metric.mem_closedBall,dist_eq_norm]
    have val := embed (o s) U V sol.smooth ref.smooth [] (by simp) (by simp) z
    exact val.trans ((mul_le_mul_of_nonneg_left rt hA).trans pointwise)
  have reach (m : ℕ) : ∃ s ∈ Icc R.start R.stop, (∃ U, R.Step j V f s U) ∧
      (s = R.stop ∨ R.start + m*ρ ≤ s) := by
    induction m with
    | zero => exact ⟨R.start,⟨le_rfl,R.times⟩,initial,Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨s,hs,⟨U,sol⟩,done⟩ := ih
      rcases done with done|past
      · exact ⟨s,hs,⟨U,sol⟩,Or.inl done⟩
      have next := advance s hs U sol
      have lower : R.start ≤ s+ρ := hs.1.trans (le_add_of_nonneg_right hρ.le)
      refine ⟨min R.stop (s+ρ),⟨le_min R.times lower,min_le_left _ _⟩,next,?_⟩
      rcases le_total R.stop (s+ρ) with h|h
      · exact Or.inl (min_eq_left h)
      · right
        rw [min_eq_right h,Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact add_le_add_right past ρ
  obtain ⟨m,hm⟩ := exists_nat_gt ((R.stop-R.start)/ρ)
  obtain ⟨s,hs,⟨U,sol⟩,last⟩ := reach m
  have finish : s = R.stop := last.resolve_right (by
    intro past
    linarith only [past,hs.2,(div_lt_iff₀ hρ).mp hm])
  subst s
  have u : R.Cauchy f U := ⟨sol.smooth,sol.solves,sol.trace⟩
  exact ⟨U,u,u.live ref room sol.sides per⟩

end Cusp.Reg.Region
