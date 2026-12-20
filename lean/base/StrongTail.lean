import SlabPassage
import ArcPropagation

/-!
# A common exterior for smooth approximations

On a fixed time interval the speed of propagation has a common bound
on the state region. We enlarge the initial support by the distance
traveled at this speed and one extra unit. The base of the comparison
band then lies entirely where the two initial traces agree.
-/
namespace Cusp.Cartesian
open Set SimpleWave StripNorm

variable {n k N : ℕ} {R L : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L}
  {f : ℝ → E} {H : Set E} {c P D₀ b : ℝ}
  {Tᵢ : ℕ → ℝ} {fᵢ W : ℕ → Space n → E}

set_option maxHeartbeats 2400000 in
theorem strong_tail
    (app : PastApproximation (axes hr period hp) aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c Tᵢ fᵢ W)
    (out : ∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → fᵢ i x = (f ∘ longitudinal n) x)
    (hb : 0 ≤ b) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, b < Tᵢ i → ∀ j, b < Tᵢ j →
      ∀ x, time n x ∈ Icc 0 b → a < |longitudinal n x| → W i x = W j x := by
  obtain ⟨ν,hν,speed⟩ := aux.sys.speed_exists 0
  refine ⟨|P| + |D₀| + ν*b + 1,by positivity,?_⟩
  intro i hi j hj
  obtain ⟨U,su,pu,gu⟩ := slab_extension (app.per i) (app.past i) hi
  obtain ⟨V,sv,pv,gv⟩ := slab_extension (app.per j) (app.past j) hj
  intro x hx far
  have within (z : Space n) (hz : time n z ∈ Icc (min 0 (time n x)) (max 0 (time n x))) :
      time n z ∈ Icc 0 b := by
    rw [min_eq_left hx.1,max_eq_right hx.1] at hz
    exact ⟨hz.1,hz.2.trans hx.2⟩
  rw [← (gu x hx.2).eq_of_nhds,← (gv x hx.2).eq_of_nhds]
  refine Reg.propagate_band (axes hr period hp) (Reg.Region.zeroOrder (ax := axes hr period hp) aux)
    aux.chart.normal speed hν.le (axes_span hr period hp) su sv pu pv
    (app.pos i) (left_mem_Icc.mpr (app.pos i).le) x ⟨hx.1,hx.2.trans hi.le⟩
    (η := 1) one_pos ?_ ?_ ?_
  · intro z hz _
    have ht := within z hz
    exact (app.phys i z ⟨ht.1,ht.2.trans_lt hi⟩).congr (gu z ht.2)
  · intro z hz _
    have ht := within z hz
    exact (app.phys j z ⟨ht.1,ht.2.trans_lt hj⟩).congr (gv z ht.2)
  · intro z hz near
    rw [sub_zero,abs_of_nonneg hx.1] at near
    have dist := abs_sub_le (longitudinal n x) (longitudinal n z) P
    rw [abs_sub_comm (longitudinal n x) (longitudinal n z)] at dist
    have shift := abs_sub_le (longitudinal n x) P 0
    rw [sub_zero,sub_zero] at shift
    have outside : D₀ ≤ |longitudinal n z-P| := by
      linarith only [dist,shift,near,far,le_abs_self D₀,mul_le_mul_of_nonneg_left hx.2 hν.le]
    rw [(gu z (hz.trans_le hb)).eq_of_nhds,(gv z (hz.trans_le hb)).eq_of_nhds,
      app.trace i z hz,app.trace j z hz,out i z hz outside,out j z hz outside]

end Cusp.Cartesian
