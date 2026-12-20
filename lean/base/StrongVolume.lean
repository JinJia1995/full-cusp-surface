import SlabVolume
import TraceNeighborhood

/-!
# The full slice integral from a bounded longitudinal interval

On a time slice the two fields agree outside the interval [-a,a].
Each spatial derivative preserves this equality on the open exterior.
The density is consequently supported in a compact subset of the cylinder.
The box of half-width a contains its entire integral at every order.
-/
namespace Cusp.Cartesian
open Set MeasureTheory StripNorm Entry SimpleWave
open scoped ContDiff

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
theorem strong_volume (hr : 0 < R) (hp : ∀ i, 0 < period i) (a : ℝ) (ha : 0 < a)
    {U V : Space n → E} {t : ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (exterior : ∀ x, time n x = t → a < |longitudinal n x| → U x = V x) (N : ℕ) :
    Integrable (fun z => spatialDensity e none N U V ((axes hr period hp).cylinder t z))
      (cylinderVolume hr period hp) ∧
    (∫ z, spatialDensity e none N U V ((axes hr period hp).cylinder t z)
      ∂cylinderVolume hr period hp) =
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t := by
  let ax := axes hr period hp
  let F := fun z => spatialDensity e none N U V (ax.cylinder t z)
  have same (x : Space n) (hx : time n x = t) (far : longitudinal n x ∉ Icc (-a) a) :
      U x = V x :=
    exterior x hx (lt_of_not_ge fun h => far (abs_le.mp h))
  have zero (z : ℝ × Icc (lower R) (upper R period)) (hz : z.1 ∉ Icc (-a) a) :
      F z = 0 := by
    obtain ⟨clock,posn⟩ := ax.cylinder_coord t z
    have far : longitudinal n (ax.cylinder t z) ∉ Icc (-a) a := by rwa [posn]
    unfold F spatialDensity
    refine Finset.sum_eq_zero fun α hα => ?_
    have eq := Reg.trace_exterior (axes ha period hp) hU hV same α
      (Cell.mem_spatialWords.mp hα).2 _ clock far
    simp [eq]
  have cont : Continuous F :=
    (Reg.spatial_cont e none N hU hV).comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
  have support : HasCompactSupport F := by
    have compact : IsCompact (Icc (-a) a ×ˢ (univ : Set (Icc (lower R) (upper R period)))) :=
      isCompact_Icc.prod isCompact_univ
    refine HasCompactSupport.of_support_subset_isCompact compact fun z hz =>
      ⟨?_,mem_univ _⟩
    by_contra h
    exact hz (zero z h)
  have hi : Integrable F (cylinderVolume hr period hp) :=
    cont.integrable_of_hasCompactSupport support
  refine ⟨hi,?_⟩
  change (∫ z, F z ∂cylinderVolume hr period hp) = _
  rw [cylinderVolume_integral hr period hp hi, Reg.mass,
    box_integral_eq hr period hp (lower a) (upper a period) (fun _ => rfl)
      (fun _ => rfl) t _ (Reg.spatial_cont e none N hU hV)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  exact integral_eq_zero_of_ae (ae_of_all _ fun y => zero (cylinderIndex hr period (x,y)) hx)

end Cusp.Cartesian
