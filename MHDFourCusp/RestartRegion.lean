import MHDFourCusp.RegularFromData

/-!
# A physical prefix with constant tails

Compactness is used here at a fixed amplitude. The support radius
of an individual solution is allowed to depend on the attained
prefix. It will not enter the uniform restart estimates.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open PressureWord (step jet step_smooth)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F : ℝ} {n N p P q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {t : ℝ} {z : Space}

theorem horizontal_step (h : DifferentiableAt ℝ W (event t z))
    (h₀ : ∀ᶠ y in 𝓝 z, W (event t y) = W (event t z)) (i : Fin 3) :
    step (some i) W (event t z) = 0 := by
  have he := (PressureRows.HasD.eval h (Divergence.dx i)).comp (event_axis t z i)
  exact he.fixed _ h₀

theorem horizontal (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ W (event t y))
    (h₀ : ∀ᶠ y in 𝓝 z, W (event t y) = W (event t z))
    {α : List (Fin 3)} (ha : α ≠ []) :
    jet (α.map some) W (event t z) = 0 := by
  induction α generalizing W with
  | nil => exact (ha rfl).elim
  | cons i α ih =>
    rw [List.map_cons,PressureWord.jet_cons]
    have eq := horizontal_step (h.self_of_nhds.differentiableAt (by simp)) h₀ i
    by_cases ht : α = []
    · subst α; exact eq
    refine ih (h.mono (fun _ hf => step_smooth hf _)) ?_ ht
    filter_upwards [h,h₀,h₀.eventually_nhds] with y hy he hg
    rw [eq]
    exact horizontal_step (hy.differentiableAt (by simp))
      (hg.mono fun _ h' => h'.trans he.symm) i

theorem horizontal_zero (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ W (event t y))
    (h₀ : ∀ᶠ y in 𝓝 z, W (event t y) = 0) {k : ℕ} (α : Word k) :
    spaceJet α W (event t z) = 0 := by
  cases k with
  | zero => rw [spaceJet_zero]; exact h₀.self_of_nhds
  | succ k =>
    exact horizontal h (by rw [h₀.self_of_nhds]; exact h₀)
      (fun he => by simpa using congrArg List.length he)

structure Roof (ε : ℝ) (T R : ℝ → ℝ) : Prop extends Interior ε T R where
  smooth_all : ContDiff ℝ ∞ R
  strictly : ∀ y, 0 < R y
  flat : ∃ D A : ℝ, ∀ y, D < |y| → R y = A

def Closed (R : ℝ → ℝ) (θ : ℝ) (p : Point) :=
  0 ≤ clock p ∧ clock p ≤ θ * R (axis p)

structure Prefix (R : ℝ → ℝ) (θ : ℝ) (g : Space → State) (V : Field) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  smooth : ContDiff ℝ ∞ V
  periodic : periodic V
  initial : ∀ z, V (event 0 z) = g z
  solves : ∀ p, Closed R θ p → ∀ᶠ x in 𝓝 p, SolvesAt V x
  tail : ∃ D : ℝ, ∀ p, Closed R θ p → D < |axis p| → V p = rest

variable {g : Space → State}

theorem Roof.shifted (he : 0 < ε) (hr : Ready ε 1 D r C T U τ a x)
    (gs : OnGraph ε B m n T U τ x) (hs : ε^50/2 < s) (hs' : s ≤ ε^50) :
    Roof ε T (lowered T s) := by
  have gr := gs.graphs _ ⟨hs.le,hs'⟩
  obtain ⟨D,hD⟩ := hr.tops.tail
  exact ⟨down he gs hs hs',gr.smooth,fun y => (div_pos
      (div_pos Family.rightFast.τ_pos (by norm_num)) he).trans_le (gr.lower y),
    D,Family.rightFast.τ/2/ε-s,fun y hy => congrArg (· - s) (hD y hy.le)⟩

theorem Region.closed (hr : Region R) (hs : s ∈ Icc 0 θ) (z : Space) :
    Closed R θ (push R (event s z)) := by
  simp only [Closed,clock_push,axis_push,clock_event,axis_event]
  exact ⟨mul_nonneg hs.1 (hr.positive _),mul_le_mul_of_nonneg_right hs.2 (hr.positive _)⟩

theorem Roof.below (he : 0 < ε) (hr : Roof ε T R) (ht : θ ∈ Icc (0:ℝ) 1)
    {p : Point} (hy : Closed R θ p) : PlaneFlow.Below T (planeProj p) := by
  apply interior_point he
  exact ⟨hy.1,hy.2.trans_lt ((mul_le_of_le_one_left
    (hr.positive _) ht.2).trans_lt (hr.margin _))⟩

theorem Roof.tail (hr : Roof ε T R) (h : Ready ε 1 D r C T U τ a x)
    (ht : θ ∈ Icc (0:ℝ) 1) {p : Point} (hy : Closed R θ p)
    (hz : 1+2*(horizon/ε) < |axis p|) : planeLift U p = rest := by
  have he := h.formation.endpoints.separation.positive
  have hb := hr.below he ht hy
  apply regular_tail h.formation.regular hb
  have hl := hb.2.trans (h.tops.horizon_bound _)
  change 1+2*(planeProj p).1 ≤ |axis p|
  linarith only [hl,hz]

theorem Roof.horizontal_tail (hr : Roof ε T R)
    (_ht : θ ∈ Icc (0:ℝ) 1) (A : ℝ) :
    ∃ B, ∀ s ∈ Icc 0 θ, ∀ z : Space, B < |z 0| →
      ∀ᶠ y in 𝓝 z, Closed R θ (event (s*R (z 0)) y) ∧ A < |y 0| := by
  obtain ⟨D,c,hD⟩ := hr.flat
  refine ⟨max D A,?_⟩
  intro s hs z hz
  have hh := max_lt_iff.mp hz
  have hu : ∀ᶠ y : Space in 𝓝 z, max D A < |y 0| :=
    continuousAt_const.eventually_lt (continuous_apply 0).continuousAt.abs hz
  filter_upwards [hu] with y hy
  refine ⟨?_,(max_lt_iff.mp hy).2⟩
  have hx := hr.toRegion.closed hs z
  rw [push_event] at hx
  simp only [Closed,clock_event,axis_event] at *
  rwa [hD (y 0) (max_lt_iff.mp hy).1,← hD (z 0) hh.1]

theorem Prefix.attained (v : Prefix R θ g V) (hr : Roof ε T R)
    (h : Ready ε 1 D r C T U τ a x) (N : ℕ) :
    Attained N R θ V (planeLift U) := by
  have he := h.formation.endpoints.separation.positive
  have hs : under R θ (fun z => ContDiffAt ℝ ∞ (V-planeLift U) z) :=
    fun t ht y hy => v.smooth.contDiffAt.sub
      (ref_smooth he h.formation.regular hr.toInterior v.time t ht y hy)
  refine ⟨v.time,fun _ _ _ _ => v.smooth.contDiffAt,
    fun t ht y _ => v.solves _ (hr.toRegion.closed ht y),v.periodic,
    modulus_of_jets N hr.toRegion hs ?_⟩
  obtain ⟨d,hd⟩ := v.tail
  obtain ⟨B,hb⟩ := hr.horizontal_tail v.time (max d (1+2*(horizon/ε)))
  refine ⟨B,?_⟩
  intro t ht z _ hz k α
  rw [axis_push,axis_event] at hz
  have hx := hb t ht z hz
  rw [push_event]
  apply horizontal_zero _ _ α
  · exact hx.mono fun y hy => v.smooth.contDiffAt.sub
      (extracted h.formation.regular (hr.below he v.time hy.1)).1
  · filter_upwards [hx] with y hy
    have hy' := max_lt_iff.mp hy.2
    rw [Pi.sub_apply,hd _ hy.1 (by rw [axis_event]; exact hy'.1),
      hr.tail h v.time hy.1 (by rw [axis_event]; exact hy'.2),sub_self]

end MHDFourCusp.MHD.CartesianEnergy
end
