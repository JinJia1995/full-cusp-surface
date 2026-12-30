import MHDFourCusp.TiltedRestart27Conclusions
import MHDFourCusp.TiltedMovingImplicit

/-!
# The terminal time gains one angular derivative

The derivative of the *physical* spacing is obtained from the unshifted
matrix G. Restricting to the last face gives a critical point equation
for the actual label. Only a first derivative of the time is used to
establish the identity. We can then apply the implicit equation at any
finite order supplied by the regular side.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10200
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof
open PressureWord.Top.Joint.Fiber.Lifted (readSpacing)
open scoped ContDiff

def lastSpacing (G : X → X →L[ℝ] Q) (y : Base) : X →L[ℝ] ℝ :=
  readSpacing.comp (G (upperFace y))

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
    {k M ε A H K l H' V t₀ : ℝ} {T Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}

theorem lastSpacing.smooth {r δ : ℝ} {n : ℕ} (hd : 0 < δ)
    (cost : ContDiffOn ℝ n G (closedStrip (-r) r δ)) :
    ContDiffOn ℝ n (lastSpacing G) (slab (-r) r) :=
  contDiffOn_const.clm_comp (cost.comp upperFace.contDiff.contDiffOn (upper_maps hd))

theorem ClosedPressureChart.last {x : Base} (h : ClosedPressureChart u i b k M ε T Y L Φ F G)
    (he : 0 < ε) (dt : Differentiable ℝ T) (hx : x ∈ slab (-(ε^8)) (ε^8)) :
    HasFDerivAt (readSpacing ∘ F ∘ upperFace)
      ((lastSpacing G x).comp (fderiv ℝ (graph T) x)) x := by
  have hd : 0 < ε^50/16 := by positivity
  have mem := upper_maps hd hx
  have d := (h.1.2.1.differentiableOn (by decide) _ mem).hasFDerivWithinAt
  have step := d.comp x upperFace.hasFDerivAt.hasFDerivWithinAt (upper_maps hd)
  have full := step.hasFDerivAt ((open_slab _ _).mem_nhds hx)
  have comp := readSpacing.hasFDerivAt.comp x full
  have eq : readSpacing.comp ((fderivWithin ℝ F (closedStrip (-(ε^8)) (ε^8) (ε^50/16))
      (upperFace x)).comp upperFace) = (lastSpacing G x).comp (fderiv ℝ (graph T) x) := by
    apply ContinuousLinearMap.ext
    intro p
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ((h.1.2.2.2.2.2.1 _ mem).2 _).2,ContinuousLinearMap.comp_apply,graph_apply dt]
    change readSpacing (G (upperFace x) (0+fderiv ℝ T x.1 p.1,p)) =
      readSpacing (G (upperFace x) (fderiv ℝ T x.1 p.1,p))
    rw [zero_add]
  exact eq ▸ comp

theorem IncomingAt.clock_law (h : IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (hk : 0 < k) (dt : Differentiable ℝ T) (z : Angles) :
    L z ∈ Ioo (-(ε^8)) (ε^8) ∧ normal (lastSpacing G) (z,L z) = 0 ∧
    lastSpacing G (z,L z) et < 0 ∧
    fderiv ℝ T z = angle_derivative (lastSpacing G (z,L z)) := by
  have pos := pow_pos he 8
  have small : slab (-(ε^8/2)) (ε^8/2) ⊆ slab (-(ε^8)) (ε^8) :=
    fun _ hx => ⟨(neg_lt_neg (half_lt_self pos)).trans hx.1,hx.2.trans (half_lt_self pos)⟩
  have good (x) (hx : x ∈ slab (-(ε^8/2)) (ε^8/2)) :
      0 ≤ (readSpacing ∘ F ∘ upperFace) x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,tube⟩ := h.2 x.1
    have lo := (tube.2.2.2.1 x.2 (Ioo_subset_Icc_self hx)).1
    simp only [sub_self] at lo
    exact (mul_nonneg (tubeLow_pos i hk).le (sq_nonneg _)).trans lo
  obtain ⟨_,inside,_,_,_,_,sign,_,_,_,_,_,coef,_⟩ := h.2 z
  have mem : (z,L z) ∈ slab (-(ε^8/2)) (ε^8/2) := inside
  have fall : lastSpacing G (z,L z) et < 0 := neg_pos.mp sign
  have eq := critical_point (L := lastSpacing G) dt
    (fun _ hx => h.1.last he dt (small hx)) good mem coef.1 fall
  exact ⟨small mem,eq.1,fall,eq.2⟩

theorem IncomingAt.gain {n : ℕ} (h : IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (hk : 0 < k) (hn : 1 ≤ n) (st : ContDiff ℝ n T)
    (cost : ContDiffOn ℝ n G (closedStrip (-(ε^8)) (ε^8) (ε^50/16))) :
    ContDiff ℝ n L ∧ ContDiff ℝ (n+1 : ℕ) T := by
  have law := h.clock_law he hk (st.differentiable (by exact_mod_cast hn))
  exact improve hn st (lastSpacing.smooth (by positivity) cost)
    (fun x hx => hk.trans_le (h.1.1.2.2.2.2.1 x hx)) (fun z => (law z).1)
    (fun z => (law z).2.1) (fun z => (law z).2.2.1) (fun z => (law z).2.2.2)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.lastSpacing.smooth
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.ClosedPressureChart.last
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.IncomingAt.clock_law
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.IncomingAt.gain
