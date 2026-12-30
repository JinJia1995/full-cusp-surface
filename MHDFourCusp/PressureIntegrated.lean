import MHDFourCusp.PressureAccumulation

/-!
# Spacetime control, including the nonnegative damping

This estimate does not require an upper bound on the energy at
intermediate times. It uses the product bound through order N−2.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (sliceSup energy damping augmented vol EndSigns bigBound CollarData)
open LowerMatrix (Prepared)
open scoped ContDiff

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {V S δ₁ B C j J₀ T A I E Z O : ℝ}


def SpaceTime (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν c c₀ : ℝ) (N : ℕ) (Γ Λ : ℝ) :=
  ∀ t ∈ Icc b.start b.stop,
    augmented b q cut ν N t + (∫ s in b.start..t, 1/2 * damping b q cut ν c c₀ N s) ≤
      amplification Γ c₀ (μ b q b.start) * (augmented b q cut ν N b.start + Λ * (t-b.start))

namespace Constants
variable (k : Constants q.e u r R D c₀ K δ₁ M H V L S j N)

variable (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
  (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
  (hs : Recovery.Small b q δ₁) (e : EndSigns b q V) (hc : 0 < c)
  (hj : 0 < J₀) (ht' : 0 ≤ T)
  (p : k.Ready b cut ν c J₀ T)
include g h a hs e hc hj ht' p

variable (hc₁ : Collar b q N j A)
include hc₁

theorem integrated (hw : ∀ s ∈ Ico b.start b.stop, sliceSup b q N S s) :
    SpaceTime b q cut ν c c₀ N (k.coefficient c J₀ T) (k.edgeCost b A) := by
  have cu : ContinuousOn (augmented b q cut ν N) (Icc b.start b.stop) :=
    (continuousOn_const (c := vol b b.start)).add (Hierarchy.energy_cont h ν N)
  refine fun _ ht => accumulate h.clock (k.coefficient_nonneg g hc hj ht')
    (k.edgeCost_nonneg b A) cu
    (continuousOn_const.mul (Hierarchy.damping_cont h ν c N)) ?_ ?_ ht
  · intro s hx
    obtain ⟨hE,hW⟩ := Hierarchy.nonneg h a N hx
    exact ⟨add_nonneg (Hierarchy.vol_pos b hx) hE,mul_nonneg (by norm_num) hW⟩
  · intro s hx
    obtain ⟨v,hv,he⟩ := k.differential g h a hs e hc hj ht' p hx
      (hw s hx) (hc₁.flux a (Ico_subset_Icc_self hx))
    exact ⟨v,hv.const_add (vol b b.start),he⟩

end Constants
end MHDFourCusp.MHD.PressureWord.Closing
end
