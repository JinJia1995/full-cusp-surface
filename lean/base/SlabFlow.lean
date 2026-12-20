import ForwardDomain
import ReverseSystem

/-!
# Comparison from either side of a time slice

We only use the equations between the comparison time c and the time
of the point. For a point before c, changing the sign of the time
coordinate and the spatial coefficients gives a forward problem with
the same bound on the propagation speed.
-/
namespace Cusp.Reg
open Set Strip SimpleWave LocalEnergy
open scoped ContDiff

variable {ι κ E : Type} {D : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {lo up : Point n} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {R ν s b c : ℝ} {u v : D → E}

set_option maxHeartbeats 2000000 in
theorem propagate_band (ax : Axes e t a y θ l lo up R)
    (sys : System e t σ C B F 0 0)
    (columns : ∀ j, ax.L (Pi.single j 1) = e (σ j))
    (speed : sys.Speed ax.k ν) (hν : 0 ≤ ν)
    (span : ∀ z, ∃ w, z = Axes.origin e t (θ z) + ax.L w)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : ∀ i, Function.Periodic u (ax.period i))
    (pv : ∀ i, Function.Periodic v (ax.period i))
    (_h : s < b) (_hc : c ∈ Icc s b) (x : D) (_hx : θ x ∈ Icc s b)
    {η : ℝ} (pos : 0 < η)
    (left : ∀ z, θ z ∈ Icc (min c (θ x)) (max c (θ x)) → |l z-l x| ≤ ν*|θ x-c|+η →
      u z ∈ sys.W ∧ Solves e t σ C u z)
    (right : ∀ z, θ z ∈ Icc (min c (θ x)) (max c (θ x)) → |l z-l x| ≤ ν*|θ x-c|+η →
      v z ∈ sys.W ∧ Solves e t σ C v z)
    (same : ∀ z, θ z = c → |l z-l x| ≤ ν*|θ x-c|+η → u z = v z) :
    u x = v x := by
  have compare (p : ConeDomain κ n u v) (here : p.contains x)
      (foot : ∀ z ∈ Icc p.lo p.up, let q := p.o p.a + p.L z
        θ q = c ∧ |l q-l x| ≤ ν*|θ x-c|+η) : u x = v x := by
    let domain : Exterior κ n u v :=
      ⟨p,fun z hz => same _ (foot z hz).1 (foot z hz).2⟩
    exact domain.equal hu hv here
  rcases lt_trichotomy c (θ x) with after | now | before
  · simp only [min_eq_left after.le,max_eq_right after.le,
      abs_of_nonneg (sub_nonneg.mpr after.le)] at left right compare
    obtain ⟨p,here,foot⟩ := forward_domain ax sys columns speed hν span pu pv
      after x (right_mem_Icc.mpr after.le) η pos left right
    exact compare p here foot
  · exact same x now.symm (by simp [now,pos.le])
  · have past : -c < (-θ) x := neg_lt_neg before
    have time (z) (hz : (-θ) z ∈ Icc (-c) ((-θ) x)) :
        θ z ∈ Icc (min c (θ x)) (max c (θ x)) := by
      rw [min_eq_right before.le,max_eq_left before.le]
      exact ⟨neg_le_neg_iff.mp hz.2,neg_le_neg_iff.mp hz.1⟩
    have duration : |θ x-c| = (-θ) x - -c := by
      rw [ContinuousLinearMap.neg_apply,neg_sub_neg,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr before.le)]
    rw [duration] at left right compare
    obtain ⟨p,here,foot⟩ := forward_domain ax.reverse sys.reverse
      (ax.reverse_columns columns) (sys.reverse_speed speed) hν (ax.reverse_span span)
      pu pv past x (right_mem_Icc.mpr past.le) η pos
      (fun z hz h => ⟨(left z (time z hz) h).1,sys.reverse_solves (left z (time z hz) h).2⟩)
      (fun z hz h => ⟨(right z (time z hz) h).1,sys.reverse_solves (right z (time z hz) h).2⟩)
    apply compare p here
    intro z hz
    exact ⟨neg_injective (foot z hz).1,(foot z hz).2⟩

end Cusp.Reg
