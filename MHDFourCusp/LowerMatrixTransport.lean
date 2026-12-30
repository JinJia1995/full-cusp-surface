import MHDFourCusp.LowerMatrixUniform

/-!
# Transport of the normalized pressure variables

Only the residual pair has to be divided by ε. On intervals of
length at most 2 ε⁵⁰ a bound C on an unscaled time derivative costs
at most 2 C ε⁴⁹ in the rescaled variables. This avoids a bound on a
normalized second derivative as an input to the propagation argument.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


open PressureEnergy (Box Space event vec)
open Top (Tube)

variable {b : Box} {t ε D C a A : ℝ} {z : Space}


def units (ε : ℝ) : Q →L[ℝ] Q :=
  let p := ContinuousLinearMap.fst ℝ State (Normal.Geometry (Fin 2) × Normal.State (Fin 2) State)
  let r := ContinuousLinearMap.snd ℝ State (Normal.Geometry (Fin 2) × Normal.State (Fin 2) State)
  p.prod (((ContinuousLinearMap.fst ℝ _ _).comp r).prod
    (ε⁻¹ • (ContinuousLinearMap.snd ℝ _ _).comp r))

theorem units_bound (he : 0 < ε) (hu : ε ≤ 1) (z : Q) :
    ‖units ε z‖ ≤ ε⁻¹ * ‖z‖ := by
  have h := le_mul_of_one_le_left (norm_nonneg z) ((one_le_inv₀ he).mpr hu)
  change ‖(z.1,z.2.1,ε⁻¹ • z.2.2)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos he]
  exact max_le ((norm_fst_le z).trans h)
    (max_le (((norm_fst_le z.2).trans (norm_snd_le z)).trans h)
      (mul_le_mul_of_nonneg_left ((norm_snd_le z.2).trans (norm_snd_le z)) (inv_pos.mpr he).le))

theorem eventually_short_units (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*C*ε^49 ≤ 1 := by
  have hh : ContinuousAt (fun ε : ℝ => 2*C*ε^49) 0 := by fun_prop
  have he := hh.eventually_lt (continuousAt_const (y := (1:ℝ))) (by simp)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

theorem jet_change (h : Strip b q cut) (α : Word) (ht : t ∈ Icc b.start b.stop)
    (hz : z ∈ Icc b.lo b.hi)
    (hd : b.On (fun x => ‖step none (jet α (state q)) x‖ ≤ C)) :
    ‖jet α (state q) (event t z) - jet α (state q) (event b.start z)‖ ≤ C*(t-b.start) := by
  have hm (s) (hs : s ∈ Icc b.start b.stop) :
      HasDerivWithinAt (fun v => jet α (state q) (event v z))
        (step none (jet α (state q)) (event s z)) (Icc b.start b.stop) s := by
    have hv : HasDerivAt (fun v => event v z) (vec .t) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    exact (((jet_smooth (h.smooth s hs z hz).packed α).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hv).hasDerivWithinAt
  have e := (convex_Icc (𝕜 := ℝ) b.start b.stop).norm_image_sub_le_of_norm_hasDerivWithin_le
    hm (fun s hs => hd s hs z hz) (left_mem_Icc.mpr b.time) ht
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at e

theorem transport (h : Strip b q cut) (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 ≤ C)
    (hs : 2*C*ε^49 ≤ 1) (ht : b.stop-b.start ≤ 2*ε^50)
    (α : Word) (hd : b.On (fun x => ‖step none (jet α (state q)) x‖ ≤ C))
    (hi : ∀ z ∈ Icc b.lo b.hi,
      ‖jet α (normalized ε ∘ state q) (event b.start z)‖ ≤ A) :
    b.On (fun x => ‖jet α (normalized ε ∘ state q) x‖ ≤ A+1) := by
  intro t ht' z hz
  let f := jet α (normalized ε ∘ state q)
  have hd' : ‖f (event t z) - f (event b.start z)‖ ≤ 1 := by
    have eq (s) (hs : s ∈ Icc b.start b.stop) :
        f (event s z) = units ε (jet α (state q) (event s z)) :=
      jet_linear (h.smooth s hs z hz).packed (units ε) α
    rw [eq t ht',eq _ (left_mem_Icc.mpr b.time),← map_sub]
    refine (units_bound he hu _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((jet_change h α ht' hz hd).trans (mul_le_mul_of_nonneg_left
        ((sub_le_sub_right ht'.2 _).trans ht) hc)) (inv_pos.mpr he).le).trans ?_
    exact (le_of_eq (by field_simp; ring)).trans hs
  have hh := norm_sub_norm_le (f (event t z)) (f (event b.start z))
  exact (sub_le_iff_le_add'.mp (hh.trans hd')).trans (add_le_add (hi z hz) le_rfl)


end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
