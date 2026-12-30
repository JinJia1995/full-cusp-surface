import MHDFourCusp.PressureAccumulation
import MHDFourCusp.TiltedPackedCutComparison
import MHDFourCusp.PressureAccumulationCombined

/-!
# Differentiating the actual weighted currents

Fix a cut. The number v is the right derivative of the minimum
spacing there. We differentiate the weight before taking a bound.
This keeps the coefficient of the signed time derivative on each
word, also at a tie between minimizers of the spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set MeasureTheory
open PressureEnergy (Box Flux event totalDiv)
open Recovery.Product (power)

def part (b : Box) (I : Finset Word) (F : Word → Flux) (m : ℝ → ℝ) (s : ℝ) :=
  ∑ α ∈ I, m s ^ (2*power α) * b.mass (F α .t) s

def face (b : Box) (I : Finset Word) (F : Word → Flux) (r s : ℝ) :=
  ∑ α ∈ I, r ^ (2*power α) * b.collar (F α) s

def signed (I : Finset Word) (F : Word → Flux) (r v : ℝ) (x : Point) :=
  ∑ α ∈ I, r ^ (2*power α) *
    ((-2 * power α * (-v / r)) * F α .t x + totalDiv (F α) x)

variable {b : Box} {s v : ℝ} {m : ℝ → ℝ}
  {I : Finset Word} {F : Word → Flux}

theorem sum_joint {f : Word → Point → ℝ} (hf : ∀ α ∈ I, b.Joint (f α)) :
    b.Joint (fun x => ∑ α ∈ I, f α x) :=
  continuousOn_finset_sum (f := fun α (p : ℝ × PressureEnergy.Space) => f α (event p.1 p.2)) I hf

theorem sum_mass {f : Word → Point → ℝ} (hf : ∀ α ∈ I, b.Joint (f α))
    (hs : s ∈ Icc b.start b.stop) :
    b.mass (fun x => ∑ α ∈ I, f α x) s = ∑ α ∈ I, b.mass (f α) s := by
  simp only [Box.mass, Finset.mul_sum]
  exact integral_finset_sum I (fun α hα => (hf α hα).integrable hs)

theorem part_eq (h : ∀ α ∈ I, b.RegularFlux (F α))
    (m : ℝ → ℝ) (hs : s ∈ Icc b.start b.stop) :
    b.mass (fun x => ∑ α ∈ I, m s ^ (2*power α) * F α .t x) s = part b I F m s := by
  rw [sum_mass (fun α ha => ((h α ha).joint .t).const_mul (m s ^ (2*power α))) hs]
  simp only [part,b.mass_const_mul]

theorem part_cont (h : ∀ α ∈ I, b.RegularFlux (F α))
    (hc : ContinuousOn m (Icc b.start b.stop))
    (hm : ∀ s ∈ Icc b.start b.stop, 0 < m s) :
    ContinuousOn (part b I F m) (Icc b.start b.stop) :=
  continuousOn_finset_sum (f := fun α s => m s ^ (2*power α) * b.mass (F α .t) s)
    I fun α hα => (hc.rpow_const fun s hs => Or.inl (hm s hs).ne').mul
      ((h α hα).joint .t).mass_cont

theorem signed_joint (h : ∀ α ∈ I, b.RegularFlux (F α)) (r v : ℝ) :
    b.Joint (signed I F r v) := by
  unfold signed
  apply sum_joint
  intro α hα
  exact ((((h α hα).joint .t).const_mul _).add (h α hα).total).const_mul _

theorem part_rate (h : ∀ α ∈ I, b.RegularFlux (F α))
    (hs : s ∈ Ico b.start b.stop) (hm : 0 < m s)
    (hd : HasDerivWithinAt m v (Ici s) s) :
    HasDerivWithinAt (part b I F m)
      (b.mass (signed I F (m s) v) s + face b I F (m s) s) (Ici s) s := by
  let u := fun α => b.mass (F α .t)
  let d := fun α => b.mass (totalDiv (F α)) s + b.collar (F α) s
  let a := fun α => -2 * power α * (-v / m s)
  let w := fun α => m s ^ (2 * power α)
  have hr := Differentiation.weighted_sum_right I power u d hm hd
    (fun α ha => (h α ha).rate hs)
  have hs' := Ico_subset_Icc_self hs
  have he : b.mass (signed I F (m s) v) s + face b I F (m s) s =
      ∑ α ∈ I, (a α * (w α * u α s) + w α * d α) := by
    unfold signed face
    rw [sum_mass (fun α ha => ((((h α ha).joint .t).const_mul (a α)).add
      (h α ha).total).const_mul (w α)) hs', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α ha => ?_
    rw [b.mass_const_mul, (((h α ha).joint .t).const_mul (a α)).mass_add
      (h α ha).total hs', b.mass_const_mul]
    unfold u d w
    ring
  rw [he]
  exact hr

end MHDFourCusp.MHD.PressureWord.Top.Joint
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.part_rate
