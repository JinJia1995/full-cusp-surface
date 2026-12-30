import MHDFourCusp.TiltedRestart27ClockAxes
import MHDFourCusp.TiltedMovingFlatBound

/-!
# Differentiating a limit with moving terminal time

Only two derivatives of the time change enter the compactness argument.
The same argument applies to each unshifted derivative of the lifted
field. Thus a high derivative of the approximate time is never needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff


open PressureWord.Top.Joint.Fiber.Roof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r δ B ε t₀ τ : ℝ} {S : ℕ → Angles → ℝ} {T : Angles → ℝ} {f : ℕ → X → E}


theorem attach_cost_two {a : Angles → ℝ} {g : X → E}
    (he : ε ∈ Ioo 0 1) (hd : 0 < δ) (hp : 0 ≤ B)
    (ha : ContDiff ℝ 11 a)
    (pa : ∀ z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun v => t₀+a v-τ) z‖ ≤ ε^16)
    (lo : ∀ z, δ < a z)
    (sm : ∀ v ∈ below a (-r) r, ContDiffAt ℝ ∞ g v)
    (fee : ∀ v ∈ below a (-r) r, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g v‖ ≤ B) :
    let W := closedStrip (-r) r δ
    let G := attach a g
    let L := attach a (fderiv ℝ g)
    ContDiffOn ℝ 2 G W ∧
    ∀ y ∈ W, ‖L y‖ ≤ B ∧
      fderivWithin ℝ G W y = (L y).comp (fderiv ℝ (place a) y) ∧
      ∀ j ≤ 2, ‖iteratedFDerivWithin ℝ j G W y‖ ≤ (Nat.factorial 2:ℝ)*B*(2:ℝ)^2 := by
  intro W G L
  have ds (v) (hv : v ∈ below a (-r) r) : ContDiffAt ℝ ∞ (fderiv ℝ g) v :=
    (sm v hv).fderiv_right (by simp)
  have dp (v) (hv : v ∈ below a (-r) r) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ g) v‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact fee _ hv _ (Nat.succ_le_succ hj)
  have low (v) (hv : v ∈ below a (-r) r) : ‖fderiv ℝ g v‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using dp _ hv 0 (by decide)
  have cL : ContDiffOn ℝ 1 L W := attach_smooth 1 hd lo (ha.of_le (by decide)) ds dp
  obtain ⟨cG,axis⟩ := attach_step 1 lo (ha.of_le (by decide))
    (fun v hv => ((sm v hv).differentiableAt (by simp)).hasFDerivAt)
    (fun _ hx => (uniform hd lo sm low).1.tendsto_at hx) cL
    (fun _ hy => if_pos hy.1.2)
  refine ⟨cG,?_⟩
  intro y hy
  have ll : ‖L y‖ ≤ B := by
    rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := W)]
    refine strip_cost (cL.of_le (by decide)) ?_ hy
    intro z hz
    rw [norm_iteratedFDeriv_zero]
    exact low _ (place_mem lo hz)
  refine ⟨ll,(axis _ hy).fderivWithin (unique_closed _ _ _ _ hy),?_⟩
  intro j hj
  have le : (j : WithTop ℕ∞) ≤ ((1+1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
  refine strip_cost (cG.of_le le) ?_ hy
  intro z hz
  have hz' := place_mem lo hz
  have fa : ContDiffAt ℝ (↑(2:ℕ) : WithTop ℕ∞) (place a) z :=
    ((place_smooth ha).of_le (by decide)).contDiffAt
  have fg : ContDiffAt ℝ (↑(2:ℕ) : WithTop ℕ∞) g (place a z) :=
    (sm _ hz').of_le (by decide)
  exact local_cost (N := 2) fa fg hp (by norm_num : (1:ℝ) ≤ 2)
    (fun n h => fee _ hz' n (by omega)) (fun n pos h => place_price ha he pa z n pos (by omega)) j hj


theorem moving_layer
    (he : ε ∈ Ioo 0 1) (hd : 0 < δ) (hp : 0 ≤ B)
    (ha : ∀ i, ContDiff ℝ 11 (S i))
    (pa : ∀ i z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun v => t₀+S i v-τ) z‖ ≤ ε^16)
    (speed : ∀ z, Tendsto (fun i => fderiv ℝ (S i) z) along (𝓝 (fderiv ℝ T z)))
    (ct : ContDiff ℝ 1 T)
    (pay : ∀ᶠ i in along, (∀ z, δ < S i z) ∧
      (∀ v ∈ below (S i) (-r) r, ContDiffAt ℝ ∞ (f i) v) ∧
      ∀ v ∈ below (S i) (-r) r, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (f i) v‖ ≤ B) :
    let W := closedStrip (-r) r δ
    let G := fun i => attach (S i) (f i)
    let L := fun i => attach (S i) (fderiv ℝ (f i))
    ContDiffOn ℝ 1 (value G) W ∧ ∀ y ∈ W,
      fderivWithin ℝ (value G) W y = (value L y).comp (fderiv ℝ (place T) y) := by
  intro W G L
  let C := (Nat.factorial 2:ℝ)*B*(2:ℝ)^2
  let D := fun i => fderivWithin ℝ (G i) W
  have hc : 0 ≤ C := by unfold C; positivity
  have hs : Convex ℝ W := convex_closed _ _ _
  have hu : UniqueDiffOn ℝ W := unique_closed _ _ _
  have paid : ∀ᶠ i in along, ContDiffOn ℝ 2 (G i) W ∧ ∀ y ∈ W,
      ‖L i y‖ ≤ B ∧ D i y = (L i y).comp (fderiv ℝ (place (S i)) y) ∧
      ∀ j ≤ 2, ‖iteratedFDerivWithin ℝ j (G i) W y‖ ≤ C := by
    filter_upwards [pay] with i hi
    exact attach_cost_two he hd hp (ha i) (pa i) hi.1 hi.2.1 hi.2.2
  have der : ∀ᶠ i in along, ∀ x ∈ W, HasFDerivWithinAt (G i) (D i x) W x :=
    paid.mono fun i h x hx => (h.1.differentiableOn (by decide) x hx).hasFDerivWithinAt
  have bd : ∀ᶠ i in along, ∀ x ∈ W, ‖G i x‖ ≤ C ∧ ‖D i x‖ ≤ C := by
    filter_upwards [paid] with i hi
    intro x hx
    have fee := (hi.2 x hx).2.2
    constructor
    · simpa only [norm_iteratedFDerivWithin_zero] using fee 0 (by decide)
    rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := W)]
    unfold D
    rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
    exact fee 1 (by decide)
  have lip : ∀ᶠ i in along, ∀ x ∈ W, ∀ y ∈ W, ‖D i y-D i x‖ ≤ C*‖y-x‖ := by
    filter_upwards [paid] with i hi
    intro x hx y hy
    refine within_lipschitz hs hu (hi.1.fderivWithin hu (by decide)) ?_ hx hy
    intro z hz
    rw [norm_iteratedFDerivWithin_fderivWithin hu hz]
    exact (hi.2 z hz).2.2 _ (by decide)
  obtain ⟨reg,limit⟩ := first G D hc hs der bd lip
  refine ⟨reg,?_⟩
  intro y hy
  rw [(limit y hy).1.fderivWithin (hu _ hy)]
  have limL : Tendsto (fun i => L i y) along (𝓝 (value L y)) :=
    bounded L y (C := B) (paid.mono fun i h => (h.2 _ hy).1)
  apply ContinuousLinearMap.ext
  intro p
  have move : Tendsto (fun i => fderiv ℝ (place (S i)) y p)
      along (𝓝 (fderiv ℝ (place T) y p)) := by
    rw [place_derivative (ct.differentiable le_rfl)]
    refine (phase_limit (y := y) (speed y.2.1) p).congr' ?_
    exact Eventually.of_forall fun i => (place_derivative ((ha i).differentiable (by decide)) y p).symm
  refine tendsto_nhds_unique ((limit y hy).2.2.eval_const p) ((apply_limit limL move).congr' ?_)
  filter_upwards [paid] with i hi
  exact (DFunLike.congr_fun (hi.2 y hy).2.1 p).symm


/-- At fixed amplitude, high bounds on unshifted derivatives can depend
on the amplitude. No such constant is inserted into a smallness argument. -/
theorem lift_layers (n : ℕ)
    (he : ε ∈ Ioo 0 1) (hd : 0 < δ) (hp : 0 ≤ B)
    (ha : ∀ i, ContDiff ℝ 11 (S i))
    (pa : ∀ i z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun v => t₀+S i v-τ) z‖ ≤ ε^16)
    (speed : ∀ z, Tendsto (fun i => fderiv ℝ (S i) z) along (𝓝 (fderiv ℝ T z)))
    (ct : ContDiff ℝ 1 T) (higher : ContDiff ℝ n T)
    (pay : ∀ᶠ i in along, (∀ z, δ < S i z) ∧
      (∀ v ∈ below (S i) (-r) r, ContDiffAt ℝ ∞ (f i) v) ∧
      ∀ v ∈ below (S i) (-r) r, ∀ j ≤ n+3, ‖iteratedFDeriv ℝ j (f i) v‖ ≤ B) :
    ContDiffOn ℝ n (value (fun i => attach (S i) (f i))) (closedStrip (-r) r δ) := by
  induction n generalizing E with
  | zero =>
    exact (moving_layer he hd hp ha pa speed ct pay).1.of_le (by simp)
  | succ n ih =>
    let L := fun i => fderiv ℝ (f i)
    have shifted : ∀ᶠ i in along, (∀ z, δ < S i z) ∧
        (∀ v ∈ below (S i) (-r) r, ContDiffAt ℝ ∞ (L i) v) ∧
        ∀ v ∈ below (S i) (-r) r, ∀ j ≤ n+3, ‖iteratedFDeriv ℝ j (L i) v‖ ≤ B := by
      filter_upwards [pay] with i h
      refine ⟨h.1,fun v hv => (h.2.1 v hv).fderiv_right (by simp),?_⟩
      intro v hv j hj
      rw [show L i = fderiv ℝ (f i) from rfl,norm_iteratedFDeriv_fderiv]
      exact h.2.2 _ hv _ (by omega)
    have dG := ih (f := L) (higher.of_le (by simp)) shifted
    obtain ⟨smooth,eq⟩ := moving_layer (f := f) (r := r) he hd hp ha pa speed ct
      (pay.mono fun i h => ⟨h.1,h.2.1,fun v hv j hj => h.2.2 v hv j (by omega)⟩)
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin (unique_closed _ _ _)]
    have placeD := (place_smooth higher).fderiv_right (m := (n : WithTop ℕ∞)) (by simp)
    exact ⟨smooth.differentiableOn le_rfl,by simp,(dG.clm_comp placeD.contDiffOn).congr eq⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end


#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.attach_cost_two
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.moving_layer
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.lift_layers
