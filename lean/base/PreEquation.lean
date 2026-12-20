import ArcCell
import PlaneDatum
import OuterInverse

/-!
# The physical equation before first compression

The inverse equation determines all directional derivatives of the
initial label. The transverse derivatives vanish. Compatibility then
reduces the physical equation to the plane wave identity.
-/
namespace Cusp.Reg.Region
open Filter Chain Normal SimpleWave Strip
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {y : ι → κ} {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R₀ : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {R : Region e t o L E k N B}

theorem Compatible.plane (eqn : R.Compatible a y b A) (ax : Axes e t a y θ l lo up R₀)
    (wave : Datum b A f w x₀) {q : D → ℝ} (hq : ContDiff ℝ ∞ q) {x : D}
    (he : (fun z => Plane.X w (θ z) (q z)) =ᶠ[𝓝 x] l)
    (hp : 0 < 1 + θ x * deriv w (q x)) :
    Solves e t R.dir R.C (f ∘ q) x := by
  have hc : Continuous (fun z => 1 + θ z * deriv w (q z)) :=
    continuous_const.add (θ.continuous.mul ((wave.speed.continuous_deriv (by simp)).comp hq.continuous))
  have near : ∀ᶠ z in 𝓝 x, 0 < 1 + θ z * deriv w (q z) :=
    (hc.tendsto x).eventually (lt_mem_nhds hp)
  filter_upwards [near,eventually_eventually_nhds.mpr he] with z hz eq
  have dq := (contDiff_infty_iff_fderiv.mp hq).1 z
  have rate := outer_rate (q := q) wave.compression.d₁ dq eq hz e
  have du (i : κ) : directional e i (f ∘ q) z =
      ((l (e i) - w (q z) * θ (e i)) / (1 + θ z * deriv w (q z))) • deriv f (q z) := by
    rw [← rate i]
    have d := ((contDiff_infty_iff_deriv.mp wave.smooth).1 (q z)).hasDerivAt.hasFDerivAt
    exact DFunLike.congr_fun (d.comp z dq.hasFDerivAt).fderiv (e i)
  have zero (i : ι) : directional e (y i) (f ∘ q) z = 0 := by
    rw [du,ax.frame.2.2.2 i,ax.frame.2.2.1 i,mul_zero,sub_zero,zero_div,zero_smul]
  have vanish : (∑ i, b.D i (f (q z)) (directional e (y i) (f ∘ q) z)) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [zero,map_zero])
  change directional e t (f ∘ q) z +
    ∑ j, R.C j (f (q z)) (directional e (R.dir j) (f ∘ q) z) = 0
  rw [eqn (f (q z)) (fun i => directional e i (f ∘ q) z),vanish,add_zero,
    du t,du a,ax.fixed,ax.time,ax.frame.2.1,ax.frame.1,mul_one,zero_sub,mul_zero,sub_zero,
    neg_div,map_smul,wave.wave,smul_smul,neg_smul,one_div,inv_mul_eq_div,neg_add_cancel]

end Cusp.Reg.Region
