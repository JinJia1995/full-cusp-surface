import MHDFourCusp.EntrancePeriodic
import MHDFourCusp.GraphDomain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A smooth graph with one maximum on each longitudinal section

An individual lift has height h + S and vanishes outside a prescribed
radius w. The factor 1 - u² ensures that the maximum is attained only
at the intended longitudinal coordinate.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.Cauchy.CuspRoof
open Cusp FullAtlas Set Filter Topology
open scoped ContDiff

def gate : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def peak (u : ℝ) := gate u * (1-u^2)

theorem peak_smooth : ContDiff ℝ ∞ peak :=
  gate.contDiff.mul (contDiff_const.sub (contDiff_id.pow 2))

theorem peak_compact : HasCompactSupport peak :=
  gate.hasCompactSupport.mul_right (f' := fun x : ℝ => 1-x^2)

theorem peak_price : ∃ L ≥ (0:ℝ), ∀ a b, |peak a-peak b| ≤ L*|a-b| := by
  obtain ⟨L,h⟩ := ContDiff.lipschitzWith_of_hasCompactSupport peak_compact peak_smooth (by simp)
  exact ⟨L,L.coe_nonneg,fun a b => by simpa only [Real.dist_eq] using h.dist_le_mul a b⟩

theorem peak_zero : peak 0 = 1 := by
  have hit : gate 0 = 1 := gate.one_of_mem_closedBall (by simp [gate])
  simp [peak,hit]

theorem peak_out {u : ℝ} (hu : 1 ≤ |u|) : peak u = 0 := by
  have out : gate u = 0 := gate.zero_of_le_dist (by
    simpa only [gate,Real.dist_eq,sub_zero] using hu)
  exact (congrArg (· * (1-u^2)) out).trans (zero_mul _)

theorem peak_bounds (u : ℝ) : 0 ≤ peak u ∧ peak u ≤ 1 := by
  rcases le_or_gt 1 |u| with hu|hu
  · rw [peak_out hu]
    exact ⟨le_rfl,zero_le_one⟩
  have h : 0 ≤ 1-u^2 := sub_nonneg.mpr (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu.le 2)
  exact ⟨mul_nonneg (gate.nonneg' u) h,
    (mul_le_of_le_one_left h gate.le_one).trans (sub_le_self _ (sq_nonneg _))⟩

theorem peak_strict {u : ℝ} (hu : u ≠ 0) : peak u < 1 := by
  rcases le_or_gt 1 |u| with big|small
  · rw [peak_out big]
    exact zero_lt_one
  have h : 0 ≤ 1-u^2 := sub_nonneg.mpr (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg u) small.le 2)
  exact (mul_le_of_le_one_left h gate.le_one).trans_lt (sub_lt_self _ (sq_pos_of_ne_zero hu))

def lift (h w : ℝ) (S X : Y 2 → ℝ) : Height :=
  fun x y => (h+S y)*peak ((x-X y)/w)

def roof (B : ℝ → ℝ) (h : ℝ) (w : Family → ℝ) (S X : SurfaceData) : Height :=
  fun x y => B x-2*h + ∑ i, lift h (w i) (S i) (X i) x y

variable {B : ℝ → ℝ} {h : ℝ} {w τ : Family → ℝ} {S X : SurfaceData}

theorem smooth {n : ℕ} (sB : ContDiff ℝ n B) (sS : ∀ i, ContDiff ℝ n (S i))
    (sX : ∀ i, ContDiff ℝ n (X i)) :
    ContDiff ℝ n (fun p : ℝ × Y 2 => roof B h w S X p.1 p.2) := by
  have c : ContDiff ℝ n peak := by
    exact peak_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ((sB.comp contDiff_fst).sub contDiff_const).add (ContDiff.sum fun i _ =>
    (contDiff_const.add ((sS i).comp contDiff_snd)).mul (c.comp
      ((contDiff_fst.sub ((sX i).comp contDiff_snd)).div_const (w i))))

theorem periodic (B : ℝ → ℝ) (h : ℝ) (w : Family → ℝ)
    (perS : ∀ i j y, S i (Terminal.turn j y) = S i y)
    (perX : ∀ i j y, X i (Terminal.turn j y) = X i y) :
    ∀ j p, top (roof B h w S X) (shift j p) = top (roof B h w S X) p := by
  intro j p
  obtain ⟨t,x,y,hp⟩ : ∃ t x y, p = event t x y :=
    ⟨_,_,_,(event_coordinates p).symm⟩
  subst p
  rw [← Terminal.turn_event]
  simp only [top,FullAtlas.long_event,transverse_event,roof,lift,perS,perX]

theorem positive (hh : 0 < h) (base : ∀ x, 2*h < B x)
    (pos : ∀ i y, 0 < S i y) (x : ℝ) (y : Y 2) :
    0 < roof B h w S X x y := by
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (base x))
    (Finset.sum_nonneg fun i _ => mul_nonneg (add_pos hh (pos i y)).le (peak_bounds _).1)

theorem vanish {r x : ℝ} {s f : Y 2 → ℝ} {y : Y 2} (hr : 0 < r)
    (outside : r ≤ |x-f y|) : lift h r s f x y = 0 := by
  have h₀ : 1 ≤ |(x-f y)/r| := by
    rw [abs_div,abs_of_pos hr,le_div_iff₀ hr,one_mul]
    exact outside
  rw [lift,peak_out h₀,mul_zero]

/-- Formula valid throughout the footprint of one lift. -/
theorem inside {i : Family} {x : ℝ} {y : Y 2}
    (wide : ∀ j, 0 < w j) (loc : |x-X i y| < w i)
    (flat : ∀ j, |x-X j y| < w j → B x = τ j) (inj : Function.Injective τ) :
    roof B h w S X x y = τ i-2*h + (h+S i y)*peak ((x-X i y)/w i) := by
  rw [roof,flat i loc,Finset.sum_eq_single i]
  · rfl
  · intro j _ neq
    apply vanish (wide j)
    exact le_of_not_gt fun h' => neq (inj ((flat j h').symm.trans (flat i loc)))
  · simp

theorem away {x : ℝ} {y : Y 2} (wide : ∀ i, 0 < w i)
    (outside : ∀ i, w i ≤ |x-X i y|) : roof B h w S X x y = B x-2*h := by
  rw [roof,Finset.sum_eq_zero (fun i _ => vanish (wide i) (outside i)),add_zero]

end MHDFourCusp.Cauchy.CuspRoof
end
#print axioms MHDFourCusp.Cauchy.CuspRoof.peak_price
#print axioms MHDFourCusp.Cauchy.CuspRoof.smooth
