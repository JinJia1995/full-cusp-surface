import SlabSystem
import SlabBounds

/-!
# Lifting a smooth Cauchy problem to the covering space

The two solutions are periodic. Their common datum on the cylinder need
not be periodic, since a single representative works for both traces.
Derivative bounds are needed only on compact longitudinal slabs.
-/
namespace Cusp.Cartesian
open Set SimpleWave StripNorm Chain

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : ℝ} {period : Fin n → ℝ}

theorem lift_step (hr : 0 < R) (hp : ∀ i, 0 < period i)
    {s q : ℝ} {g U : Space n → E} {A : E → E →L[ℝ] E}
    {D : Fin n → E → E →L[ℝ] E} {Ω : Set E}
    (h : CauchyStep e none (some 0) (fun i : Fin n => some i.succ) (directions D) A
      (axes hr period hp).period Ω (axes hr period hp).cylinder s q
      (fun z => g ((axes hr period hp).cylinder s z)) U) :
    ∀ x, time n x ∈ Icc s q → U x ∈ Ω ∧ ContDiffAt ℝ 1 U x ∧ equation A D U x := by
  intro x hx
  obtain ⟨inside, smooth, eqn⟩ := h.full (axes_span hr period hp) x hx
  exact ⟨inside, smooth.of_le (by simp), eqn⟩

theorem lift_trace (hr : 0 < R) (hp : ∀ i, 0 < period i)
    {s q r : ℝ} {g U V : Space n → E} {A : E → E →L[ℝ] E}
    {D : Fin n → E → E →L[ℝ] E} {Ω : Set E}
    (hU : CauchyStep e none (some 0) (fun i : Fin n => some i.succ) (directions D) A
      (axes hr period hp).period Ω (axes hr period hp).cylinder s q
      (fun z => g ((axes hr period hp).cylinder s z)) U)
    (hV : CauchyStep e none (some 0) (fun i : Fin n => some i.succ) (directions D) A
      (axes hr period hp).period Ω (axes hr period hp).cylinder s r
      (fun z => g ((axes hr period hp).cylinder s z)) V) :
    ∀ x, time n x = s → U x = V x := by
  intro x hx
  obtain ⟨z,Δ,loc,pu,pv⟩ := (axes hr period hp).cylinder_pair (axes_span hr period hp)
    hU.2.1 hV.2.1 x
  rw [loc, pu _, pv _, hx, hU.1 z, hV.1 z]

theorem slab_gradient_bound (period : Fin n → ℝ) (a s b : ℝ) (U : Space n → E)
    (sm : ∀ x, time n x ∈ Icc s b → ContDiffAt ℝ 1 U x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc s b, ∀ z ∈ Icc (lower a) (upper a period), ∀ i : Index n,
      ‖directional e i U (Axes.origin e none t + spatial n z)‖ ≤ L := by
  let X : ℝ × Strip.Point n → Space n := fun p => Axes.origin e none p.1 + spatial n p.2
  have cx : Continuous X :=
    (continuous_fst.smul continuous_const).add ((spatial n).continuous.comp continuous_snd)
  let K := Icc s b ×ˢ Icc (lower a) (upper a period)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have cont (i : Index n) : ContinuousOn (fun p => directional e i U (X p)) K := by
    intro p hp
    have clock : time n (X p) = p.1 := by simp [X, Axes.origin, time, e]
    have reg := sm (X p) (by rw [clock]; exact hp.1)
    have h := ((reg.fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := e i))).continuousAt
    exact (h.comp (x := p) cx.continuousAt).continuousWithinAt
  choose C bound using fun i => hk.exists_bound_of_continuousOn (cont i)
  obtain ⟨L, hL⟩ := (finite_range C).exists_le
  refine ⟨max L 0, le_max_right _ _, fun t ht z hz i => ?_⟩
  exact (bound i (t,z) ⟨ht,hz⟩).trans ((hL _ (mem_range_self i)).trans (le_max_left _ _))

end Cusp.Cartesian
