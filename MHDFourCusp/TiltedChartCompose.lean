import MHDFourCusp.TiltedChartOpenSmooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Physical derivative estimates from pulled derivatives on a closed cell

A bound at one point is enough for composition. Only the inner clock map
is required to be globally smooth. Equality on the closed cell suffices:
one need not extend the pressure chart to a larger cell to differentiate
at a seam or at a longitudinal endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)
open FullSine (X)
open FullBoundary (Problem Development)
open History (angleFrom liftAngle speed)
open scoped ContDiff

theorem compose_order_normed (N : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → Point} {g : Point → E} {x : X} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffAt ℝ ∞ g (f x))
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (bound : ∀ j : ℕ, j ≤ N → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (inner : ∀ j : ℕ, j ≤ N → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ N.factorial*C*D^N := by
  have smooth : (N : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (N : ℕ∞)))
  let V := _root_.interior {v | ContDiffAt ℝ N g v}
  have op : IsOpen V := isOpen_interior
  have mem : f x ∈ V := mem_interior_iff_mem_nhds.mpr
    ((hg.of_le smooth).eventually (by simp))
  have reg : ContDiffOn ℝ N g V := by
    intro v hv
    exact (show ContDiffAt ℝ N g v from interior_subset hv).contDiffWithinAt
  have pre := op.preimage hf.continuous
  have hmem : x ∈ f ⁻¹' V := mem
  have deg : (n : WithTop ℕ∞) ≤ N := by exact_mod_cast hn
  have sm : ContDiffOn ℝ N f (f ⁻¹' V) := (hf.of_le smooth).contDiffOn
  have b := norm_iteratedFDerivWithin_comp_le (C := C) (D := D) reg sm deg
    op.uniqueDiffOn pre.uniqueDiffOn (mapsTo_preimage f V) hmem
    (fun j hj => by rw [iteratedFDerivWithin_of_isOpen j op mem]; exact bound j (hj.trans hn))
    (fun j hj hj' => by
      rw [iteratedFDerivWithin_of_isOpen j pre hmem]
      exact (inner j (hj'.trans hn)).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_of_isOpen n pre hmem] at b
  have fac : (n.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hn
  apply b.trans
  gcongr
  exact hD

theorem compose_order (N : ℕ) {f : X → Point} {g : Point → ℝ} {x : X} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffAt ℝ ∞ g (f x))
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (bound : ∀ j : ℕ, j ≤ N → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (inner : ∀ j : ℕ, j ≤ N → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ N.factorial*C*D^N :=
  compose_order_normed N hf hg hC hD bound inner n hn

theorem compose_four {f : X → Point} {g : Point → ℝ} {x : X} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffAt ℝ ∞ g (f x))
    (hC : 0 ≤ C) (hD : 1 ≤ D)
    (bound : ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (inner : ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (n : ℕ) (hn : n ≤ 4) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ 24*C*D^4 :=
  by simpa only [show Nat.factorial 4 = 24 by decide,Nat.cast_ofNat] using
       compose_order 4 hf hg hC hD bound inner n hn

/-- Change the angular representative without differentiating a
piecewise choice of representatives. -/
theorem lifted_translate {q : Chart} {t₀ : ℝ} {z : Angles} {y : Cusp.Strip.Point 2}
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (hc : ∀ j : Fin 2, 0 < Real.cos (y j.succ-z j)) (t : ℝ) (n : ℕ) :
    let θ : Angles := fun j => z j + Real.arcsin (Real.sin (y j.succ-z j))
    iteratedFDeriv ℝ n (liftedSpacing q t₀) (t,θ,y 0) =
      iteratedFDeriv ℝ n (liftedSpacing q t₀) (t,(fun j => y j.succ),y 0) := by
  intro θ
  let δ : X := (0,(fun j => y j.succ - θ j),0)
  have period : (fun v : X => liftedSpacing q t₀ (v+δ)) = liftedSpacing q t₀ := by
    funext v
    let center : Angles := fun j => v.2.1 j - θ j + z j
    let u : Cusp.Strip.Point 2 := Fin.cases v.2.2 (v+δ).2.1
    have arg (j : Fin 2) : u j.succ-center j = y j.succ-z j := by
      simp only [u,δ,center,Fin.cases_succ,Prod.snd_add,Prod.fst_add,Pi.add_apply]
      ring
    have shift := liftedSpacing_eq q t₀ per center u (fun j => by rw [arg]; exact hc j) v.1
    have eq : (fun j : Fin 2 => center j + Real.arcsin (Real.sin (u j.succ-center j))) = v.2.1 := by
      funext j
      rw [arg]
      exact (add_assoc _ _ _).trans (sub_add_cancel _ (θ j))
    rw [eq] at shift
    simpa only [liftedSpacing,δ,u,Prod.fst_add,Prod.snd_add,add_zero,Fin.cases_zero] using shift.symm
  have base : (t,θ,y 0) + δ = (t,(fun j => y j.succ),y 0) := by
    ext j <;> simp [δ]
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := liftedSpacing q t₀) n δ (t,θ,y 0)
  rw [period,base] at h
  exact h

/-- The inverse need only agree with the strip map on the closed
angular and longitudinal cell, not across its boundary. -/
theorem on_closed_cell_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E} {r : ℝ} {x : X} (hr : 0 < r)
    (angle : x.2.1 ∈ Icc 0 (fun _ => 2*Real.pi)) (normal : x.2.2 ∈ Icc (-r) r)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (agree : ∀ v : X, v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) →
      v.2.2 ∈ Icc (-r) r → f v = g v) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  let S := Set.pi (univ : Set (Fin 2)) (fun _ => Icc 0 (2*Real.pi))
  have U : UniqueDiffOn ℝ S := UniqueDiffOn.univ_pi _ _ _ (fun _ => uniqueDiffOn_Icc Real.two_pi_pos)
  let W : Set X := univ ×ˢ S ×ˢ Icc (-r) r
  have V : UniqueDiffOn ℝ W := uniqueDiffOn_univ.prod (U.prod (uniqueDiffOn_Icc (neg_lt_self hr)))
  have hx : x ∈ W := ⟨mem_univ _,(fun j _ => ⟨angle.1 j,angle.2 j⟩),normal⟩
  have eq : EqOn f g W := fun v hv =>
    agree v ⟨fun j => (hv.2.1 j (mem_univ _)).1,fun j => (hv.2.1 j (mem_univ _)).2⟩ hv.2.2
  have h := iteratedFDerivWithin_congr (𝕜 := ℝ) eq hx n
  rw [iteratedFDerivWithin_eq_iteratedFDeriv V (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv V (hg.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))) hx] at h
  exact h

theorem on_closed_cell {f g : X → ℝ} {r : ℝ} {x : X} (hr : 0 < r)
    (angle : x.2.1 ∈ Icc 0 (fun _ => 2*Real.pi)) (normal : x.2.2 ∈ Icc (-r) r)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (agree : ∀ v : X, v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) →
      v.2.2 ∈ Icc (-r) r → f v = g v) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x :=
  on_closed_cell_normed hr angle normal hf hg agree n

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
