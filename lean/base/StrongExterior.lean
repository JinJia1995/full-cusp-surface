import StrongTail
import BranchSystem

/-!
# Agreement with the plane datum in the exterior

Choose the exterior so that the base of each comparison band misses
the support of the perturbation and lies on one constant side of the
plane datum. The constant state belongs to the allowed set because it
occurs at the point of the initial slice directly below the given point.
The two ends of the plane datum may have different constant values.
-/
namespace Cusp.Cartesian
open Set SimpleWave StripNorm
open scoped ContDiff

variable {n k N : ℕ} {R L : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L}
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω H : Set E}
  {c P D₀ b : ℝ} {Tᵢ : ℕ → ℝ} {fᵢ W : ℕ → Space n → E}

set_option maxHeartbeats 3000000 in
theorem strong_exterior (prof : Branch.Profile A f w x₀ Ω)
    (app : PastApproximation (axes hr period hp) aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c Tᵢ fᵢ W)
    (out : ∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → fᵢ i x = (f ∘ longitudinal n) x)
    (hb : 0 ≤ b) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, b < Tᵢ i → ∀ x, time n x ∈ Icc 0 b →
      a < |longitudinal n x| → W i x = (f ∘ longitudinal n) x := by
  obtain ⟨ν,hν,speed⟩ := aux.sys.speed_exists 0
  obtain ⟨r,flat⟩ := prof.stationary
  refine ⟨|P| + |D₀| + |r| + ν*b + 1,by positivity,?_⟩
  intro i hi
  obtain ⟨U,su,pu,gu⟩ := slab_extension (app.per i) (app.past i) hi
  intro x hx far
  have travel := mul_le_mul_of_nonneg_left hx.2 hν.le
  have radius : 0 ≤ ν*time n x + 1 :=
    add_nonneg (mul_nonneg hν.le hx.1) zero_le_one
  have same (z : Space n) (hz : time n z = 0)
      (near : |longitudinal n z-longitudinal n x| ≤ ν*time n x+1) :
      W i z = f (longitudinal n x) := by
    have dist := abs_sub_le (longitudinal n x) (longitudinal n z) P
    rw [abs_sub_comm (longitudinal n x) (longitudinal n z)] at dist
    have shift := abs_sub_le (longitudinal n x) P 0
    rw [sub_zero,sub_zero] at shift
    have outside : D₀ ≤ |longitudinal n z-P| := by
      linarith only [dist,shift,near,far,travel,le_abs_self D₀,abs_nonneg r]
    rw [app.trace i z hz,out i z hz outside,Function.comp_apply]
    apply flat
    have gap : r + (ν*time n x+1) < |longitudinal n x| := by
      linarith only [far,travel,abs_nonneg P,abs_nonneg D₀,le_abs_self r]
    obtain ⟨hl,hu⟩ := abs_le.mp near
    rcases le_total 0 (longitudinal n x) with pos | neg
    · rw [abs_of_nonneg pos] at gap
      exact Or.inl ⟨by linarith only [hl,gap],by linarith only [gap,radius]⟩
    · rw [abs_of_nonpos neg] at gap
      exact Or.inr ⟨by linarith only [hu,gap],by linarith only [gap,radius]⟩
  have state : f (longitudinal n x) ∈ aux.sys.W := by
    let z₀ := x - time n x • e (n := n) none
    have hz : time n z₀ = 0 := by simp [z₀,time,e]
    have hx₀ : longitudinal n z₀ = longitudinal n x := by simp [z₀,longitudinal,e]
    rw [← same z₀ hz (by rw [hx₀,sub_self,abs_zero]; exact radius)]
    exact (app.phys i z₀ (by rw [hz]; exact ⟨le_rfl,app.pos i⟩)).1
  let V := fun _ : Space n => f (longitudinal n x)
  have sv : ContDiff ℝ ∞ V := contDiff_const
  have pv (j) : Function.Periodic V ((axes hr period hp).period j) := fun _ => rfl
  rw [← (gu x hx.2).eq_of_nhds]
  refine Reg.propagate_band (axes hr period hp) (Reg.Region.zeroOrder (ax := axes hr period hp) aux)
    aux.chart.normal speed hν.le (axes_span hr period hp) su sv pu pv
    (app.pos i) (left_mem_Icc.mpr (app.pos i).le) x ⟨hx.1,hx.2.trans hi.le⟩
    (η := 1) one_pos ?_ ?_ ?_
  · intro z hz _
    rw [min_eq_left hx.1,max_eq_right hx.1] at hz
    have ht := hz.2.trans hx.2
    exact (app.phys i z ⟨hz.1,ht.trans_lt hi⟩).congr (gu z ht)
  · intro z _ _
    refine ⟨state,Filter.Eventually.of_forall ?_⟩
    intro y
    simp [V,Chain.directional]
  · intro z hz near
    rw [sub_zero,abs_of_nonneg hx.1] at near
    rw [(gu z (hz.trans_le hb)).eq_of_nhds]
    exact same z hz near

end Cusp.Cartesian
