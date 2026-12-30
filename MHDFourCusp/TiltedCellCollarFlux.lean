import MHDFourCusp.TiltedCellCurrent
import MHDFourCusp.PressureCollarUnits

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open SmallFrozen (scaleCoeff)
open scoped ContDiff

/-- A uniform collar flux bound on the pulled highest word. The bound is
on the ordinary pulled jet only where the fixed cutoff changes. No
interior lower bound on the spacing is used. -/
theorem entranceWord_collar_uniform {e : Eigen} {K : Set Q} {j : ℝ}
    (hc : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hA : ∀ z ∈ K, ContDiffAt ℝ 1 Top.form z) (hj : 0 < j) :
    ∃ P ≥ (0:ℝ), ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (α : Word) (b : Box) (s ε G B : ℝ),
      0 < ε → ε ≤ 1 → 0 ≤ G → 0 ≤ B → q.e = e.scaled ε → t Divergence.dt = 1 →
      (∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
        let x := event s z
        let p := affineClock t d₀ g x
        LowerMatrix.normalized ε (state q p) ∈ K ∧ j ≤ q.J p ∧ |g x| ≤ G ∧
        (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (PressureRows.clockChange t Divergence.dt g y) = g y) ∧
        ‖jet α (state q ∘ affineClock t d₀ g) x‖ ≤ B) →
      |b.collar (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g) s| ≤
        Hierarchy.cutVariation b * (G * (P * B^2)) := by
  obtain ⟨P,hP,hbound⟩ := Hierarchy.scaled_pairs_bound hc hr hA hj
  refine ⟨2*P,by positivity,?_⟩
  intro q t d₀ g α b s ε G B hε hε' hG hB hq ht hcut
  apply Hierarchy.collar_integral
  intro z hz hs
  let x := event s z
  let p := affineClock t d₀ g x
  let z₀ := LowerMatrix.normalized ε (state q p)
  let w := jet α (state q ∘ affineClock t d₀ g) x
  obtain ⟨hz₀,hJ,hg,hgi,hw⟩ := hcut z hz hs
  let c₀ := scaleCoeff ε ((symbols e).coeff z₀)
  let A₀ := Top.form z₀
  have hcoeff : c q p = c₀ := SmallDensity.chart_coeff hε.ne' hq (hr _ hz₀)
  have hform : A q p = A₀ := rfl
  have hh : entranceWordColumn q t d₀ g α p = StripNorm.column w :=
    (entranceWordColumn_germ q t d₀ g α x ht hgi).self_of_nhds
  let f := columnCurrent q (entranceWordColumn q t d₀ g α) .a p
  let f₀ := Hierarchy.geometryPair c₀ A₀ w
  have hpair : f + f₀ = StripNorm.collarPair c₀ A₀ w := by
    unfold f f₀
    rw [← hcoeff, ← hform]
    simp only [columnCurrent, PressureEnergy.Graph.Z, matrix, hh]
    rfl
  obtain ⟨hgeo,hpair',_⟩ := hbound ε ⟨hε.le,hε'⟩ z₀ hz₀ hJ 0 (by norm_num) w
  have hpair'' : |f + f₀| ≤ P * ‖w‖^2 := by rw [hpair]; exact hpair'
  have hb₀ : |f| ≤ (2*P) * ‖w‖^2 := by
    have hs₀ := abs_sub (f + f₀) f₀
    rw [add_sub_cancel_right] at hs₀
    exact hs₀.trans ((add_le_add hpair'' hgeo).trans_eq (by ring))
  have hb₁ : |f| ≤ (2*P) * B^2 :=
    hb₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  change |g x * f| ≤ _
  rw [abs_mul]
  exact mul_le_mul hg hb₁ (abs_nonneg _) hG

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entranceWord_collar_uniform
