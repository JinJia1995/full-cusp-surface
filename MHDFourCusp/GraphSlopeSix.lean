import MHDFourCusp.GraphEnergySix
import MHDFourCusp.TiltedSlice

/-!
# The extra scalar slot for restarting a physical solution

The passive slot of the graph data is the slope. Its derivatives of
orders zero through six use derivatives one through seven of the
height. A flat exterior gives these seven bounds and supplies an
integrable majorant on the cylinder. The fractional time s only
multiplies the height, so the same bound works down to s = 0.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set Filter Topology MeasureTheory
open PressureRows (HasD D)
open scoped ContDiff

variable {R : ℝ → ℝ} {M H L s : ℝ} {K : Set State} {g : Datum}

namespace HeightSix

def jet (R : ℝ → ℝ) (s : ℝ) (k : ℕ) (z : Space) := s * iteratedDeriv (k+1) R (z 0)

theorem deriv_eq (hR : ContDiff ℝ ∞ R) (s x : ℝ) :
    deriv (fun y => s * R y) x = s * deriv R x :=
  ((hR.differentiable (by simp) x).hasDerivAt.const_mul s).deriv

theorem smooth (hR : ContDiff ℝ ∞ R) (s : ℝ) (k : ℕ) : ContDiff ℝ ∞ (jet R s k) :=
  CartesianEnergy.Six.Height.scaled_smooth hR s (k+1)

theorem derivative (hR : ContDiff ℝ ∞ R) (s : ℝ) (k : ℕ) (z : Space) (i : Fin 3) :
    HasD z (spatialAxis i) (jet R s k) (if i = 0 then jet R s (k+1) z else 0) :=
  CartesianEnergy.Six.Height.derivative hR s (k+1) z i

theorem zero (α : List (Fin 3)) :
    Chain.mixed spatialAxis α (fun _ => (0:ℝ)) = fun _ => 0 := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    have he : Chain.directional spatialAxis i (fun _ => (0:ℝ)) = fun _ => 0 := by
      funext z
      simp [Chain.directional]
    rw [Chain.mixed_cons,he,ih]

/-- A transverse letter kills the stationary slope. -/
theorem mixed (hR : ContDiff ℝ ∞ R) (s : ℝ) (k : ℕ) (α : List (Fin 3)) :
    Chain.mixed spatialAxis α (jet R s k) = jet R s (k+α.length) ∨
    Chain.mixed spatialAxis α (jet R s k) = fun _ => 0 := by
  induction α generalizing k with
  | nil => exact Or.inl rfl
  | cons i α ih =>
    rw [Chain.mixed_cons,List.length_cons,show k+(α.length+1) = k+1+α.length by omega]
    by_cases hi : i = 0
    · have h : Chain.directional spatialAxis i (jet R s k) = jet R s (k+1) := by
        funext z
        exact (derivative hR s k z i).value.trans (if_pos hi)
      rw [h]
      exact ih _
    · have h : Chain.directional spatialAxis i (jet R s k) = fun _ => 0 := by
        funext z
        exact (derivative hR s k z i).value.trans (if_neg hi)
      rw [h,zero]
      exact Or.inr rfl

theorem vanishes (flat : ∀ x, M ≤ |x| → deriv R x = 0) (s : ℝ)
    (k : ℕ) (z : Space) (hz : M < |z 0|) : jet R s k z = 0 := by
  have he (m : ℕ) (x : ℝ) (hx : M < |x|) : iteratedDeriv (m+1) R x = 0 := by
    induction m generalizing x with
    | zero => rw [iteratedDeriv_one,flat x hx.le]
    | succ m ih =>
      have hv : iteratedDeriv (m+1) R =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_id.abs).eventually_mem hx] with y hy
        exact ih y hy
      rw [iteratedDeriv_succ,hv.deriv_eq,deriv_const']
  rw [jet,he k _ hz,mul_zero]

theorem bound (hR : ContDiff ℝ ∞ R) (flat : ∀ x, M ≤ |x| → deriv R x = 0) :
    ∃ L > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, Six (fun z => deriv (fun x => s * R x) (z 0)) L := by
  obtain ⟨H,hH,h⟩ := Regional.flat_jet_bound hR flat
  let major := (cell M).indicator (fun _ => H^2)
  have hi : IntegrableOn major cylinder := by
    have hc : IntegrableOn (fun _ => H^2) (cell M) := continuousOn_const.integrableOn_Icc
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hc).integrableOn
  let A := ∫ z in cylinder, major z
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s hs α hα
  have h₀ : (fun z : Space => deriv (fun x => s * R x) (z 0)) = jet R s 0 := by
    funext z
    rw [deriv_eq hR,jet,iteratedDeriv_one]
  rw [h₀]
  have hf := ((Embedding.mixed_smooth spatialAxis α (smooth hR s 0)).continuous.norm.pow 2).continuousOn
    (s := cylinder)
  have hp (z) (hz : z ∈ cylinder) : ‖Chain.mixed spatialAxis α (jet R s 0) z‖^2 ≤ major z := by
    have hn : 0 ≤ major z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    rcases mixed hR s 0 α with he|he
    · rw [he,zero_add]
      by_cases hx : |z 0| ≤ M
      · rw [show major z = H^2 from indicator_of_mem (mem_cell.mpr ⟨hx,hz⟩) _]
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [Real.norm_eq_abs,jet,abs_mul,abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (h _ hα _)
      · rw [vanishes flat _ _ _ (lt_of_not_ge hx),norm_zero]
        simpa using hn
    · rw [he,norm_zero]
      simpa using hn
  obtain ⟨hj,hb⟩ := squeeze hf (fun _ _ => sq_nonneg _) hi hp
  exact ⟨hj,hb.trans (le_max_right _ _)⟩

end HeightSix
end MHDFourCusp.MHD.GraphStep
end
