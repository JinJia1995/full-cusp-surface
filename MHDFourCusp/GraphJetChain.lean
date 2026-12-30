import MHDFourCusp.CylinderSobolev
import MHDFourCusp.DifferenceJets
import MHDFourCusp.SumTrace

/-!
# Spatial derivatives restricted to a longitudinal time graph

The time graph has physical time s R(x). Every transverse letter
commutes with restriction. A single final longitudinal letter acts
by ∂x + s R'(x) ∂t. This order requires only a first derivative bound
on R. All identities retain the given order of the physical word.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set
open Divergence (Field dx)
open PressureRows (HasD D)
open PressureWord (step jet step_smooth jet_smooth)
open scoped ContDiff

variable {R : ℝ → ℝ} {s : ℝ} {f W : Field} {α : List (Fin 3)} {j : ℕ}

def restrictGraph (R : ℝ → ℝ) (s : ℝ) (f : Field) (z : Space) : State :=
  f (push R (event s z))

theorem restrictGraph_smooth (hr : ContDiff ℝ ∞ R)
    (hf : ∀ z, ContDiffAt ℝ ∞ f (push R (event s z))) :
    ContDiff ℝ ∞ (restrictGraph R s f) := by
  have he : ContDiff ℝ ∞ (event s) := contDiff_const.add (Cartesian.spatial 2).contDiff
  have hp : ContDiff ℝ ∞ (push R) :=
    contDiff_id.add ((clock.contDiff.mul
      ((hr.comp axis.contDiff).sub contDiff_const)).smul contDiff_const)
  exact contDiff_iff_contDiffAt.mpr fun z => (hf z).comp z (hp.comp he).contDiffAt

theorem restrictGraph_spaceJet_smooth (hr : ContDiff ℝ ∞ R)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event s z))) (β : Word j) :
    ContDiff ℝ ∞ (restrictGraph R s (spaceJet β W)) :=
  restrictGraph_smooth hr (fun z => spaceJet_smooth β (hw z))

theorem event_axis (s : ℝ) (z : Space) (i : Fin 3) :
    HasD z (spatialAxis i) (event s) (dx i) := by
  have hs : HasD z (spatialAxis i) (Cartesian.spatial 2) (dx i) := by
    refine ⟨(Cartesian.spatial 2).differentiableAt,?_⟩
    rw [D,(Cartesian.spatial 2).fderiv,spatialAxis,Cartesian.spatial_single]
    rfl
  exact ((HasD.const z (spatialAxis i) (s • vec .t)).add hs).change (zero_add _)

theorem restrictGraph_transverse_step (hr : ContDiff ℝ 2 R)
    (hf : ∀ z, DifferentiableAt ℝ f (push R (event s z))) (i : Fin 3) (hi : i ≠ 0) :
    Chain.directional spatialAxis i (restrictGraph R s f) =
      restrictGraph R s (step (some i) f) := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    funext z
    have he := (push_y hr (event s z) i).comp (event_axis s z i.succ)
    exact ((HasD.eval (hf z) (vec (.y i))).comp (f := fun x => push R (event s x)) he).value

theorem restrictGraph_longitudinal_step (hr : ContDiff ℝ 2 R) (z : Space)
    (hf : DifferentiableAt ℝ f (push R (event s z))) :
    Chain.directional spatialAxis 0 (restrictGraph R s f) z =
      step (some 0) f (push R (event s z)) +
        (s * deriv R (z 0)) • step none f (push R (event s z)) := by
  have he := (push_a hr (event s z)).comp (event_axis s z 0)
  rw [clock_event,axis_event] at he
  have h := (HasD.eval hf _).comp (f := fun x => push R (event s x)) he
  refine h.value.trans ?_
  rw [D,map_add,map_smul]
  rfl

/-- The equality is an equality of functions on all of spatial
space, so it can be differentiated once more. -/
theorem cylinderJet_transverse_eq (hr : ContDiff ℝ ∞ R)
    (hf : ∀ z, ContDiffAt ℝ ∞ f (push R (event s z))) (hα : 0 ∉ α) :
    cylinderJet α (restrictGraph R s f) =
      restrictGraph R s (jet (α.map some) f) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    simp only [List.mem_cons,not_or] at hα
    obtain ⟨hi,ha⟩ := hα
    rw [cylinderJet,Chain.mixed_cons,restrictGraph_transverse_step (hr.of_le (by decide))
      (fun z => (hf z).differentiableAt (by simp)) i (Ne.symm hi),
      List.map_cons,PressureWord.jet_cons]
    exact ih (fun z => step_smooth (hf z) _) ha

theorem cylinderJet_transverse (hr : ContDiff ℝ ∞ R)
    (hf : ∀ z, ContDiffAt ℝ ∞ f (push R (event s z))) (hα : 0 ∉ α) (z : Space) :
    cylinderJet α (restrictGraph R s f) z =
      jet (α.map some) f (push R (event s z)) :=
  congrFun (cylinderJet_transverse_eq hr hf hα) z

theorem cylinderJet_append_zero (hr : ContDiff ℝ ∞ R)
    (hf : ∀ z, ContDiffAt ℝ ∞ f (push R (event s z))) (hα : 0 ∉ α) (z : Space) :
    cylinderJet (α ++ [0]) (restrictGraph R s f) z =
      step (some 0) (jet (α.map some) f) (push R (event s z)) +
        (s * deriv R (z 0)) • step none (jet (α.map some) f) (push R (event s z)) := by
  have he : cylinderJet (α ++ [0]) (restrictGraph R s f) =
      Chain.directional spatialAxis 0 (cylinderJet α (restrictGraph R s f)) :=
    Embedding.mixed_append spatialAxis α [0] _
  rw [he,cylinderJet_transverse_eq hr hf hα]
  exact restrictGraph_longitudinal_step (hr.of_le (by decide)) z
    ((jet_smooth (hf z) _).differentiableAt (by simp))

/-- The appended word is explicit and works for every physical
field. No derivative commutation or regularity is used here. -/
def appendWord (β : Word j) (α : List (Fin 3)) : Word (j+α.length) :=
  Fin.append β α.get

theorem spaceJet_appendWord (β : Word j) (α : List (Fin 3)) (W : Field) :
    spaceJet (appendWord β α) W = jet (α.map some) (spaceJet β W) := by
  rw [spaceJet,appendWord,List.ofFn_fin_append,List.ofFn_get,List.map_append]
  exact Embedding.mixed_append Cartesian.e _ _ W

theorem jet_spaceJet (β : Word j) (α : List (Fin 3)) (W : Field) :
    ∃ γ : Word (j+α.length), jet (α.map some) (spaceJet β W) = spaceJet γ W :=
  ⟨appendWord β α,(spaceJet_appendWord β α W).symm⟩

theorem step_spaceJet (β : Word j) (i : Fin 3) (W : Field) :
    step (some i) (spaceJet β W) = spaceJet (appendWord β [i]) W :=
  (spaceJet_appendWord β [i] W).symm

/-- One word works simultaneously on the whole graph, for the
transverse jet and both terms of its longitudinal derivative. -/
theorem cylinderJet_spaceJet (hr : ContDiff ℝ ∞ R)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event s z)))
    (β : Word j) (hα : 0 ∉ α) :
    ∃ γ : Word (j+α.length),
      cylinderJet α (restrictGraph R s (spaceJet β W)) = restrictGraph R s (spaceJet γ W) ∧
      ∀ z, cylinderJet (α ++ [0]) (restrictGraph R s (spaceJet β W)) z =
        step (some 0) (spaceJet γ W) (push R (event s z)) +
          (s * deriv R (z 0)) • step none (spaceJet γ W) (push R (event s z)) := by
  have hf (z) := spaceJet_smooth β (hw z)
  refine ⟨appendWord β α,?_,fun z => ?_⟩
  · rw [spaceJet_appendWord]
    exact cylinderJet_transverse_eq hr hf hα
  · rw [spaceJet_appendWord]
    exact cylinderJet_append_zero hr hf hα z

/-- The slope restriction enters only when estimating the last
letter. We keep the physical time derivative separate. -/
theorem graph_step_bound {x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : |x| ≤ 1/2)
    (u v : State) :
    ‖u + (s*x) • v‖^2 ≤ 2*‖u‖^2 + (1/2)*‖v‖^2 := by
  have h : |s*x| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hx
  have hv : ‖(s*x) • v‖ ≤ (1/2)*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hb := (norm_add_le u _).trans (add_le_add_left hv ‖u‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  linarith only [sq_nonneg (‖u‖ - (1/2)*‖v‖)]

theorem cylinderJet_spaceJet_bound (hr : ContDiff ℝ ∞ R)
    (hs : s ∈ Icc (0:ℝ) 1) (hx : ∀ x, |deriv R x| ≤ 1/2)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event s z)))
    (β : Word j) (hα : 0 ∉ α) :
    ∃ (γ : Word (j+α.length)) (ξ : Word (j+α.length+1)),
      cylinderJet α (restrictGraph R s (spaceJet β W)) = restrictGraph R s (spaceJet γ W) ∧
      ∀ z, ‖cylinderJet (α ++ [0]) (restrictGraph R s (spaceJet β W)) z‖^2 ≤
        2*‖spaceJet ξ W (push R (event s z))‖^2 +
        (1/2)*‖step none (spaceJet γ W) (push R (event s z))‖^2 := by
  obtain ⟨γ,hg,h⟩ := cylinderJet_spaceJet hr hw β hα
  refine ⟨γ,appendWord γ [0],hg,?_⟩
  intro z
  rw [h z,step_spaceJet]
  exact graph_step_bound hs (hx _) _ _

end MHDFourCusp.MHD.CartesianEnergy
end
