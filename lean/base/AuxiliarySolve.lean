import ConeStrip

/-!
# Local existence near the modified reference data

The auxiliary existence time may be fixed using any positive radius
around the modified reference. To stay inside half the available
state margin we reduce this radius once more using the spatial
embedding on the auxiliary cell.
-/
namespace Cusp.Reg
open Set Strip
open scoped ContDiff

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D} {M : ℝ}

/-- Require local solvability only for data close to the prescribed
trace in spatial mass and pointwise in the state space. -/
def Region.NearSolve (R : Region e t o L E K N M) (j : Fin (n+1)) (ref : D → E) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ f : D → E, ContDiff ℝ ∞ f →
    Cone.Transverse R.lo R.up o L j R.start R.stop f f →
    (∀ z ∈ Icc R.lo R.up, f (o R.start + L z) ∈
      Metric.closedBall (ref (o R.start + L z)) (R.gap/2)) →
    mass e t N R.lo R.up o L f ref R.start ≤ η^2 →
    ∃ U : D → E, R.Cauchy f U ∧ Cone.Transverse R.lo R.up o L j R.start R.stop U U

variable [CompleteSpace E] {j : Fin (n+1)} {pre aux : Region e t o L E K N M}
  {first : MovingRegion pre j} {τ : ℝ} {χ : D → ℝ}

set_option maxHeartbeats 1200000 in
theorem prepare_near (join : Handoff pre aux first τ χ) (p : E) (V Z : D → E)
    (smooth : ContDiff ℝ ∞ V) (auxRef : aux.Cauchy (modify χ p V) Z)
    (room : aux.Reference Z) (per : Cone.Transverse aux.lo aux.up o L j aux.start aux.stop Z Z)
    (localSolve : aux.NearSolve j (modify χ p V)) :
    ∃ d : ℝ, 0 < d ∧ ∀ U : D → E, Live pre j U V →
      Cone.Transverse aux.lo aux.up o L j aux.start aux.stop (modify χ p U) (modify χ p U) →
      mass e t N pre.lo pre.up o L U V 0 ≤ d^2 →
      ∃ Y, Prepared pre aux j χ p U V Y Z := by
  obtain ⟨η,hη,solve⟩ := localSolve
  obtain ⟨B,hB,embed⟩ := low_uniform (E := E) aux.chart.widths L e t aux.dir
    aux.sys.spatial aux.chart.normal aux.order
  let ρ := min η ((aux.gap/2)/(1+B))
  have hρ : 0 < ρ := lt_min hη (div_pos (half_pos aux.pos) (by positivity))
  have size : B*ρ ≤ aux.gap/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+B)).mp
      (show ρ ≤ (aux.gap/2)/(1+B) from min_le_right _ _)
    rw [mul_comm B]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hρ.le).trans h
  obtain ⟨d,hd,step⟩ := transfer_bounds join hρ
  refine ⟨d,hd,?_⟩
  intro U live hper init
  let f := modify χ p U
  let g := modify χ p V
  have hf : ContDiff ℝ ∞ f := modify_smooth p join.smooth live.regular.hu
  have hg : ContDiff ℝ ∞ g := modify_smooth p join.smooth smooth
  have small := (step 1 zero_le_one le_rfl U V f g live hf hg
    (fun z _ => modify_sub χ p U V _) (by rwa [one_mul])).2
  rw [one_mul] at small
  have rt : Real.sqrt (mass e t N aux.lo aux.up o L f g aux.start) ≤ ρ :=
    (Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq hρ.le)
  have state (z) (hz : z ∈ Icc aux.lo aux.up) :
      f (o aux.start + L z) ∈ Metric.closedBall (g (o aux.start + L z)) (aux.gap/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have val := embed (o aux.start) f g hf hg [] (by simp) (by simp) ⟨z,hz⟩
    exact val.trans ((mul_le_mul_of_nonneg_left rt hB).trans size)
  obtain ⟨Y,hy,py⟩ := solve f hf hper state
    (small.trans (pow_le_pow_left₀ hρ.le (min_le_left _ _) 2))
  refine ⟨Y,live,⟨hy,auxRef,room⟩,?_⟩
  intro s hs i hi z w hw
  exact ⟨(py s hs i hi z w hw).1,(per s hs i hi z w hw).1⟩

end Cusp.Reg
