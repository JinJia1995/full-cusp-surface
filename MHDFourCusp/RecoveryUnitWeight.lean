import MHDFourCusp.RecoveryWeight

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube μ)
open scoped BigOperators

def UnitDensity (b : Box) (q : Chart) (B M L : ℝ) : Prop :=
  b.On fun x => ∀ β : Word,
    normalSq q β x ≤ B^2 *
      (stateCost M L * (Top.current q (none :: β) .t x +
        ∑ i, Top.current q (sideIndex i :: β) .t x) +
       geoCost M L * (∑ i, Geometry.current q (sideIndex i :: β) .t x) +
       lowerSq q β x)

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c₀ B M L t : ℝ} {β α : Word} {N : ℕ}
private theorem joint_sum {I : Type} [Fintype I] {f : I → Point → ℝ}
    (hf : ∀ i, b.Joint (f i)) : b.Joint (fun x => ∑ i, f i x) :=
  continuousOn_finset_sum (f := fun i (p : ℝ × PressureEnergy.Space) => f i (PressureEnergy.event p.1 p.2))
    Finset.univ (fun i _ => hf i)

private theorem mass_sum {I : Type} [Fintype I] {f : I → Point → ℝ}
    (hf : ∀ i, b.Joint (f i)) (ht : t ∈ Icc b.start b.stop) :
    b.mass (fun x => ∑ i, f i x) t = ∑ i, b.mass (f i) t := by
  simp only [PressureEnergy.Box.mass, Finset.mul_sum]
  exact MeasureTheory.integral_finset_sum Finset.univ (fun i _ => (hf i).integrable ht)


variable (h : Tube b q cut u r R D c₀)
include h

theorem normal_mass_local (e : UnitDensity b q B M L) (ht : t ∈ Icc b.start b.stop) (β : Word) :
    b.mass (normalSq q β) t ≤ B^2 *
      (stateCost M L * (Top.energy b q (none :: β) t +
        ∑ i, Top.energy b q (sideIndex i :: β) t) +
       geoCost M L * (∑ i, b.mass (Geometry.current q (sideIndex i :: β) .t) t) +
       b.mass (lowerSq q β) t) := by
  have ht₁ := (h.top_current (none :: β)).joint .t
  have hy (i) := (h.top_current (sideIndex i :: β)).joint .t
  have hg (i) := (h.geometric (sideIndex i :: β)).joint .t
  have he := (ht₁.add (joint_sum hy)).const_mul (stateCost M L)
  have hf := (joint_sum hg).const_mul (geoCost M L)
  have hl := lower_joint h.toStrip β
  have hb := (normal_joint h.toStrip β).mass_le (((he.add hf).add hl).const_mul (B^2))
    (fun s ha z hz => e s ha z hz β) ht
  rw [b.mass_const_mul, (he.add hf).mass_add hl ht, he.mass_add hf ht,
    b.mass_const_mul, b.mass_const_mul, ht₁.mass_add (joint_sum hy) ht,
    mass_sum hy ht, mass_sum hg ht] at hb
  exact hb

theorem normal_weighted_local (e : UnitDensity b q B M L) (hstate : 0 ≤ stateCost M L) (hgeo : 0 ≤ geoCost M L) (ht : t ∈ Icc b.start b.stop)
    (hn : β.length + 1 = N) (hp : β.count none ≤ α.count none) :
    adjusted b q N α t * b.mass (normalSq q β) t ≤
      B^2 * (cost M L * control b q N t + adjusted b q N α t * b.mass (lowerSq q β) t) := by
  let w := adjusted b q N α t
  have hu := covered h ht hn hp
  have h₁ : w * (Top.energy b q (none :: β) t + ∑ i, Top.energy b q (sideIndex i :: β) t)
      ≤ 3 * control b q N t := by
    rw [Fin.sum_univ_two]
    unfold w
    linarith only [(hu none).1, (hu (sideIndex 0)).1, (hu (sideIndex 1)).1]
  have h₂ : w * (∑ i, b.mass (Geometry.current q (sideIndex i :: β) .t) t)
      ≤ 2 * control b q N t := by
    rw [Fin.sum_univ_two]
    unfold w
    linarith only [(hu (sideIndex 0)).2, (hu (sideIndex 1)).2]
  refine (mul_le_mul_of_nonneg_left (normal_mass_local h e ht β) (adjusted_nonneg h ht N α)).trans ?_
  rw [mul_left_comm _ (B^2), mul_add, cost]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hstate
  have h₄ := mul_le_mul_of_nonneg_left h₂ hgeo
  unfold w at h₃ h₄
  linarith only [h₃,h₄]

end MHDFourCusp.MHD.PressureWord.Recovery
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.normal_weighted_local
