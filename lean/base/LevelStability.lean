import ConeBox

/-!
# Stability of a level interval from the initial spatial mass

The threshold for comparing the values and the slopes is chosen
before the physical fields, time, fiber and endpoints. On a periodic
lift a point on the fiber may be represented in the moving box by
any common period of the two fields.
-/
namespace Cusp.Reg
open FromGraph Normal Strip Chain Set
open scoped ContDiff

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {k : Fin (n+1)} {R : Region e t o L E K N B}

omit [DecidableEq κ] [Fintype κ] in
theorem level_periodic_word {U : D → E} {Δ : D} (h : Function.Periodic U Δ)
    (e : κ → D) (α : List κ) (x : D) : mixed e α U (x+Δ) = mixed e α U x := by
  have eq : (fun z => U (z+Δ)) = U := funext h
  exact congrFun ((StripNorm.mixed_translate e α U Δ).symm.trans (congrArg (mixed e α) eq)) x

variable [CompleteSpace E]

/- The same tolerance applies to the empty word and each first
spatial derivative. The estimate also includes all words of length
at most K+1. -/
set_option maxHeartbeats 1700000 in
theorem MovingRegion.level_closeness (P : MovingRegion R k) (ℓ : E →L[ℝ] ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ →
    ∀ s ∈ Icc R.start R.stop, ∀ z ∈ Icc (P.d.left s) (P.d.right s),
    ∀ Δ : D, Function.Periodic U Δ → Function.Periodic V Δ →
    ∀ α : List κ, α.length ≤ K+1 → t ∉ α →
      |ℓ (mixed e α U (o s + L z + Δ)) - ℓ (mixed e α V (o s + L z + Δ))| ≤ η := by
  obtain ⟨A,hA,embed⟩ := cone_low_uniform (E := E) (P.d.widths le_rfl)
    L e t R.dir R.sys.spatial P.d.cell.normal R.order
  obtain ⟨G,ε,hG,hε,bound⟩ := R.sys.cone_comparison P.d P.speed R.order R.pos
  let H := ‖ℓ‖ * A
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg _) hA
  let q := η / (1 + H)
  have hq : 0 < q := div_pos hη (by positivity)
  have hscale : H*q ≤ η := by
    unfold q
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+H),mul_comm H]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.le
  refine ⟨min ε (q^2/G),lt_min hε (by positivity),?_⟩
  intro U V sol init s hs z hz Δ hu hv α hα ht
  have grow := (bound U V sol.regular sol.sides (init.trans (min_le_left _ _)) s hs).1
  have small : P.d.movingMass N U V s ≤ q^2 := by
    refine grow.trans ?_
    rw [mul_comm G]
    exact (le_div_iff₀ hG).mp (init.trans (min_le_right _ _))
  have rt : Real.sqrt (P.d.movingMass N U V s) ≤ q :=
    (Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq hq.le)
  have low := embed _ _ (P.d.nested hs.2).1 (P.d.nested hs.2).2
    (o s) U V sol.regular.hu sol.regular.hv α hα ht ⟨z,hz⟩
  rw [level_periodic_word hu,level_periodic_word hv,← map_sub,← Real.norm_eq_abs]
  refine (ℓ.le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (low.trans (mul_le_mul_of_nonneg_left rt hA))
    (norm_nonneg ℓ)).trans ?_
  rw [← mul_assoc]
  exact hscale

/- Use half the reference margin to obtain strict inequalities
for the actual field even when the reference margins are attained. -/
set_option maxHeartbeats 1800000 in
theorem MovingRegion.level_stability_periodic (P : MovingRegion R k) (b : Symbols ι E)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ →
    ∀ s ∈ Icc R.start R.stop, ∀ a : κ, a ≠ t →
    ∀ (l : D →L[ℝ] ℝ) (U₀ : E) (x : D) (m M : ℝ), m ≤ M →
    (∀ r ∈ Icc m M, ∃ z ∈ Icc (P.d.left s) (P.d.right s), ∃ Δ : D,
      o s + L z + Δ = x + (r-l x) • e a ∧ Function.Periodic U Δ ∧ Function.Periodic V Δ) →
    (∀ r ∈ Icc m M, c ≤ branchSlope e a l b V x r) →
    branchLabel e a l b U₀ V x m + ε ≤ l x →
    l x ≤ branchLabel e a l b U₀ V x M - ε →
    (∀ r ∈ Icc m M, c/2 ≤ branchSlope e a l b U x r) ∧
    branchLabel e a l b U₀ U x m < l x ∧ l x < branchLabel e a l b U₀ U x M ∧
    ∃ u v, InnerRoot (branchLabel e a l b U₀ U x) m M (l x) u ∧
      InnerRoot (branchLabel e a l b U₀ V x) m M (l x) v ∧ |u-v| ≤ ε/c := by
  obtain ⟨δ,hd,close⟩ := P.level_closeness b.ℓ (lt_min (half_pos he) (half_pos hc))
  refine ⟨δ,hd,?_⟩
  intro U V sol init s hs a ha l U₀ x m M ord cover slope left right
  have err (r : ℝ) (hr : r ∈ Icc m M) :
      |branchLabel e a l b U₀ U x r - branchLabel e a l b U₀ V x r| ≤ ε/2 ∧
      |branchSlope e a l b U x r - branchSlope e a l b V x r| ≤ c/2 := by
    obtain ⟨z,hz,Δ,eq,hu,hv⟩ := cover r hr
    have test := close U V sol init s hs z hz Δ hu hv
    unfold branchLabel branchSlope
    rw [← eq,map_sub,map_sub,sub_sub_sub_cancel_right]
    exact ⟨(test [] (by simp) (by simp)).trans (min_le_left _ _),
      (test [a] (by simp) (by simp [Ne.symm ha])).trans (min_le_right _ _)⟩
  obtain ⟨low,u,v,hu,hv,d⟩ := inverse_pair ord hc
    (fun r _ => branch_deriv sol.regular.hu x r)
    (fun r _ => branch_deriv sol.regular.hv x r) slope
    (fun r hr => (err r hr).1) (fun r hr => (err r hr).2)
    (a := l x) (by linarith only [he,left]) (by linarith only [he,right])
  refine ⟨low,?_,?_,u,v,hu,hv,d.trans (div_le_div_of_nonneg_right (half_le_self he.le) hc.le)⟩
  · linarith only [he,left,(abs_le.mp (err m (left_mem_Icc.mpr ord)).1).2]
  · linarith only [he,right,(abs_le.mp (err M (right_mem_Icc.mpr ord)).1).1]

/-- In a single physical cell all representatives use period zero. -/
theorem MovingRegion.level_stability (P : MovingRegion R k) (b : Symbols ι E)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ →
    ∀ s ∈ Icc R.start R.stop, ∀ a : κ, a ≠ t →
    ∀ (l : D →L[ℝ] ℝ) (U₀ : E) (x : D) (m M : ℝ), m ≤ M →
    (∀ r ∈ Icc m M, ∃ z ∈ Icc (P.d.left s) (P.d.right s),
      o s + L z = x + (r-l x) • e a) →
    (∀ r ∈ Icc m M, c ≤ branchSlope e a l b V x r) →
    branchLabel e a l b U₀ V x m + ε ≤ l x →
    l x ≤ branchLabel e a l b U₀ V x M - ε →
    (∀ r ∈ Icc m M, c/2 ≤ branchSlope e a l b U x r) ∧
    branchLabel e a l b U₀ U x m < l x ∧ l x < branchLabel e a l b U₀ U x M ∧
    ∃ u v, InnerRoot (branchLabel e a l b U₀ U x) m M (l x) u ∧
      InnerRoot (branchLabel e a l b U₀ V x) m M (l x) v ∧ |u-v| ≤ ε/c := by
  obtain ⟨δ,hd,step⟩ := P.level_stability_periodic b hc he
  refine ⟨δ,hd,?_⟩
  intro U V sol init s hs a ha l U₀ x m M ord cover
  refine step U V sol init s hs a ha l U₀ x m M ord ?_
  intro r hr
  obtain ⟨z,hz,eq⟩ := cover r hr
  exact ⟨z,hz,0,(add_zero _).trans eq,fun y => by rw [add_zero],fun y => by rw [add_zero]⟩

end Cusp.Reg
