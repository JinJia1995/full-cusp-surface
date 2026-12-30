import MHDFourCusp.GraphPhysicalSix

/-!
# Multiplication by a height derivative on a graph

The first longitudinal derivative of the pullback introduces the
factor s R'. Subsequent letters can fall on that factor. This file
gives the uniform product estimate with the order of the height
derivative recorded explicitly.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open Divergence (Field SolvesAt)
open PressureWord (step jet step_smooth jet_smooth terms)
open scoped ContDiff

variable {K : Set State} {B H L : ℝ} {n m a b : ℕ}

open PressureRows (D HasD)
namespace Six

structure Height (H : ℝ) (R : ℝ → ℝ) (s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ R
  time : s ∈ Icc (0:ℝ) 1
  jets : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, |iteratedDeriv k R x| ≤ H

namespace Height

variable {R : ℝ → ℝ}

theorem iterated (hR : ContDiff ℝ ∞ R) (m : ℕ) : ContDiff ℝ ∞ (iteratedDeriv m R) := by
  induction m with
  | zero => exact hR
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem scaled_smooth (hR : ContDiff ℝ ∞ R) (s : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (fun z : Space => s * iteratedDeriv m R (z 0)) :=
  contDiff_const.mul ((iterated hR _).comp (contDiff_apply ℝ ℝ 0))

theorem derivative (hR : ContDiff ℝ ∞ R) (s : ℝ) (m : ℕ) (z : Space) (i : Fin 3) :
    HasD z (spatialAxis i) (fun y => s * iteratedDeriv m R (y 0))
      (if i = 0 then s * iteratedDeriv (m+1) R (z 0) else 0) := by
  let A : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hi : HasD z (spatialAxis i) A (spatialAxis i 0) :=
    ⟨A.differentiableAt,by rw [D,A.fderiv]; rfl⟩
  have hr := ((iterated hR m).differentiable (by simp)) (A z)
  have hd := (HasD.eval hr (spatialAxis i 0)).comp (f := A) hi
  refine ((HasD.const z (spatialAxis i) s).smul hd).change ?_
  simp only [zero_smul,zero_mul,zero_add,smul_eq_mul,D,spatialAxis,Pi.single_apply]
  by_cases he : i = 0
  · subst i
    simp only [if_true,fderiv_deriv,iteratedDeriv_succ]
    rfl
  · rw [if_neg (Ne.symm he),map_zero,mul_zero,if_neg he]

end Height

/-- Only the evaluation event has the state, PDE and low derivative
hypotheses. Smoothness along the full slice is used for chain rules. -/
structure GraphPoint (K : Set State) (B H : ℝ) where
  R : ℝ → ℝ
  s : ℝ
  z : Space
  U : Field
  height : Height H R s
  smooth : ∀ y, ContDiffAt ℝ ∞ U (push R (event s y))
  data : At K B U (push R (event s z))

abbrev GraphFn (K : Set State) (B H : ℝ) := GraphPoint K B H → Space → State

/-- Directional derivatives in the three spatial coordinates. -/
abbrev dir (i : Fin 3) (f : Space → State) := Chain.directional spatialAxis i f

theorem dir_smooth (i : Fin 3) {f : Space → State} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dir i f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem cyl_add {f g : Space → State}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : List (Fin 3)) :
    cylinderJet α (fun y => f y + g y) =
      fun y => cylinderJet α f y + cylinderJet α g y := by
  induction α generalizing f g with
  | nil => rfl
  | cons i α ih =>
    have he : dir i (fun y => f y + g y) = fun y => dir i f y + dir i g y := by
      funext z
      exact DFunLike.congr_fun (((hf.differentiable (by simp) z).hasFDerivAt.add
        (hg.differentiable (by simp) z).hasFDerivAt).fderiv) _
    simp only [cylinderJet,Chain.mixed_cons]
    unfold dir at he
    rw [he]
    exact ih (dir_smooth _ hf) (dir_smooth _ hg)

namespace GraphPoint
variable (p : GraphPoint K B H)

def target := push p.R (event p.s p.z)
def size := spatialSix p.U p.target
def scale (m : ℕ) (y : Space) := p.s * iteratedDeriv m p.R (y 0)
def trace (β : PressureWord.Word) := restrictGraph p.R p.s (jet β p.U)

theorem trace_smooth (β : PressureWord.Word) : ContDiff ℝ ∞ (p.trace β) :=
  restrictGraph_smooth p.height.smooth (fun y => jet_smooth (p.smooth y) β)

theorem nonneg : 0 ≤ p.size := spatialSix_nonneg _ _

theorem scale_smooth (m : ℕ) : ContDiff ℝ ∞ (p.scale m) :=
  Height.scaled_smooth p.height.smooth p.s m

theorem scale_bound (hm : 1 ≤ m) (hn : m ≤ 6) : |p.scale m p.z| ≤ |H| := by
  rw [scale,abs_mul,abs_of_nonneg p.height.time.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) p.height.time.2).trans
    ((p.height.jets _ hm hn _).trans (le_abs_self H))

theorem scale_dir (y : Space) (m : ℕ) (i : Fin 3) :
    HasD y (spatialAxis i) (p.scale m)
      (if i = 0 then p.scale (m+1) y else 0) :=
  Height.derivative p.height.smooth p.s m y i

theorem scale_product (m : ℕ) (i : Fin 3) {f : Space → State} (hf : ContDiff ℝ ∞ f) :
    dir i (fun y => p.scale m y • f y) = fun y =>
      (if i = 0 then p.scale (m+1) y else 0) • f y + p.scale m y • dir i f y := by
  funext y
  exact ((p.scale_dir y m i).smul (HasD.eval (hf.differentiable (by simp) y) _)).value

end GraphPoint

def Bound (α : List (Fin 3)) (f : GraphFn K B H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖cylinderJet α (f p) p.z‖ ≤ C * p.size

namespace Bound

variable {α : List (Fin 3)} {f g : GraphFn K B H}

theorem congr (hf : Bound α f) (he : ∀ p, f p = g p) : Bound α g := by
  rwa [← funext he]

theorem add (hf : Bound α f) (hg : Bound α g)
    (hf' : ∀ p, ContDiff ℝ ∞ (f p)) (hg' : ∀ p, ContDiff ℝ ∞ (g p)) :
    Bound α (fun p y => f p y + g p y) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨C,hC,hc⟩ := hg
  refine ⟨A+C,add_nonneg hA hC,?_⟩
  intro p
  rw [cyl_add (hf' p) (hg' p),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha p) (hc p))

theorem cons {i : Fin 3} (h : Bound α (fun p => dir i (f p))) :
    Bound (i::α) f := h

/-- To differentiate a product through n letters we only use
derivatives of f through n, and of R through m+n. -/
theorem product (m : ℕ) (hm : 1 ≤ m) (hn : m+α.length ≤ 6)
    (hf : ∀ p, ContDiff ℝ ∞ (f p))
    (h : ∀ β : List (Fin 3), β.length ≤ α.length → Bound β f) :
    Bound α (fun p y => p.scale m y • f p y) := by
  induction α generalizing m f with
  | nil =>
    obtain ⟨C,hC,hc⟩ := h [] le_rfl
    refine ⟨|H| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
    intro p
    change ‖p.scale m p.z • f p p.z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (p.scale_bound hm hn) (hc p) (norm_nonneg _) (abs_nonneg _)
  | cons i α ih =>
    rw [List.length_cons] at hn
    have ht := ih (f := fun p => dir i (f p)) m hm (by omega)
      (fun p => dir_smooth i (hf p)) (fun β hβ => h (i::β) (by simpa using hβ))
    apply cons
    by_cases hi : i = 0
    · have hu := ih (f := f) (m+1) (by omega) (by omega) hf
        (fun β hβ => h β (by simp; omega))
      refine (hu.add ht (fun p => (p.scale_smooth _).smul (hf p))
        (fun p => (p.scale_smooth _).smul (dir_smooth _ (hf p)))).congr ?_
      intro p
      rw [p.scale_product _ _ (hf p)]
      simp only [if_pos hi]
    · refine ht.congr ?_
      intro p
      rw [p.scale_product _ _ (hf p)]
      simp only [if_neg hi,zero_smul,zero_add]

end Bound
end Six
end MHDFourCusp.MHD.CartesianEnergy
end
