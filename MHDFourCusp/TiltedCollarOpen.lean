import MHDFourCusp.TiltedCollarNeighborhood

/-!
# A common open regularity test for all clocks

At a lateral point we integrate a single pulled time word to keep the
state and the tilt in the smooth spectral ball. At an interior point
we return nearby angular representatives to the fundamental cell.
Neither argument requires a lower bound uniform up to the final time.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullBoundary Set Filter Topology Fiber
open Cartesian (time spaceProj)
open FullCover (Angles Slope)
open PressureRows (Chart D Axis dy label)
open Fiber.CollarInverse (fundamental_shift label_translate shift_graph periodic_smooth)
open scoped ContDiff
local notation "τ" => (2*Real.pi)
local notation "Space" => Strip.Point 2

variable {q f : Chart} {x v : Point} {y : Space} {z : Angles}
  {m : ℕ} {ε s t₀ R T d Y C : ℝ} {w : Slope}

/-- A period of the two fields transports their smooth jets and the arguments
of the eigensystem. The C² and pressure-gauge conditions at the target are
already known on a neighborhood by finite-order openness. -/
theorem periodic_return (valid : q.Valid x) (hv : label v = 0)
    (perΦ : Function.Periodic q.Φ v) (perU : Function.Periodic q.u v)
    (good : Smooth q (x+v)) : Smooth q x := by
  have g := shift_graph perΦ hv x
  have field := good.physical
  rw [g] at field
  have args : q.args (x+v) = q.args x := by
    have der : fderiv ℝ q.Φ (x+v) = fderiv ℝ q.Φ x := by
      rw [← fderiv_comp_add_right,funext perΦ]
    simp only [Chart.args,Chart.U,g,perU _,Chart.K,D,der]
  refine ⟨valid,periodic_smooth perU field,periodic_smooth perΦ good.graph,?_,?_⟩
  · rw [← args]; exact good.speed
  · rw [← args]; exact good.vector

theorem neighboring_interior (hs : s ∈ Ioo 0 T) (hy : |y 0| < R)
    (perΦ : ∀ j : Axis, Function.Periodic q.Φ (τ • dy j))
    (perU : ∀ j : Axis, Function.Periodic q.u (τ • dy j))
    (z : Angles) (w : Slope) (d ε t₀ : ℝ) :
    let F := entranceClock t₀ ε (torusProfile z d w)
    Smooth q (F (atLabel s y)) →
    (∀ r ∈ Ioo 0 T, ∀ a : Space, |a 0| < R →
      (∀ j : Axis, a j.succ ∈ Icc 0 τ) → Smooth q (F (atLabel r a))) →
    ∀ᶠ p in 𝓝 (atLabel s y), Smooth q (F p) := by
  intro F central cells
  have cont : Continuous F := (entranceClock_smooth t₀ ε (torusProfile_smooth z d w)).continuous
  have near := cont.continuousAt.tendsto.eventually central.valid_germ
  have times : ∀ᶠ p in 𝓝 (atLabel s y), time 2 p ∈ Ioo 0 T :=
    (time 2).continuous.continuousAt.tendsto.eventually
      (isOpen_Ioo.eventually_mem (by rw [instant]; exact hs))
  have low : Continuous (fun p : Point => |spaceProj 2 p 0|) :=
    ((continuous_apply 0).comp (spaceProj 2).continuous).abs
  have labels : ∀ᶠ p in 𝓝 (atLabel s y), |spaceProj 2 p 0| < R :=
    low.continuousAt.eventually_lt continuousAt_const (by simpa only [projected] using hy)
  filter_upwards [near,times,labels] with p hv ht ha
  obtain ⟨v,hv₀,cell,shift⟩ := fundamental_shift (spaceProj 2 p)
  have good := cells _ ht (spaceProj 2 p+v)
    (by simpa only [Pi.add_apply,hv₀,add_zero]) cell
  have eq : F (p + Cartesian.spatial 2 v) = F p + Cartesian.spatial 2 v := by
    have fixed := shift _ (torusProfile_periodic z d w) p
    simp only [F,entranceClock,Pi.add_apply,Cartesian.spatial_none,add_zero,fixed]
    abel
  rw [label_translate,reconstruct,eq] at good
  exact periodic_return hv hv₀ (shift _ perΦ) (shift _ perU) good

theorem clock_inside (z : Angles) (he : 0 < ε) (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d)
    (hs : s ∈ Ioc 0 (2*ε^50)) (t₀ : ℝ) (y : Space) :
    ∃ t ∈ Ioo t₀ (t₀+6*ε^50),
      entranceClock t₀ ε (torusProfile z d w) (atLabel s y) = atLabel t y := by
  let ψ := torusProfile z d w
  have h : |ε*ψ (atLabel s y)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (torusProfile_bound z hw _) he.le).trans
      (by linarith only [small])
  have hv := abs_le.mp h
  have pos : 0 < 1+ε*ψ (atLabel s y) := by linarith only [hv.1]
  have top : 1+ε*ψ (atLabel s y) ≤ 2 := by linarith only [hv.2]
  rw [entranceClock_ray]
  refine ⟨_,⟨lt_add_of_pos_right _ (mul_pos hs.1 pos),?_⟩,rfl⟩
  change t₀+s*(1+ε*ψ (atLabel s y)) < _
  have upper := mul_le_mul_of_nonneg_left top hs.1.le
  linarith only [hs.2,upper,pow_pos he 50]

/-- This test includes both closed ends of the label interval. In
particular it supplies the exterior side of a neighborhood at a wall. -/
theorem open_wall_threshold (C Y R : ℝ) (hY : 0 ≤ Y) (hm : 1 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q f : Chart} {t₀ s A d : ℝ} {y : Space} {w : Slope} {i : Family} (z : Angles),
      let F := entranceClock t₀ ε (torusProfile z d w)
      ε*d ≤ 1/12 → ‖w‖ ≤ d → s ∈ Ioc 0 (2*ε^50) →
      q.e = (fixedEigen i).scaled ε → q.e = f.e → q.u = f.u →
      q.Φ (atLabel t₀ y) = f.Φ (atLabel t₀ y) →
      dist (q.args (atLabel t₀ y)) (MHD.rest,0) ≤ R*ε →
      Interior u f.u t₀ (ε^8/4) (6*ε^50) ε A (2*m+1) (foot f t₀ y) →
      OnCuts f y m t₀ ε C Y →
      (∀ r ∈ Icc 0 s, Smooth q (F (atLabel r y))) →
      ∀ᶠ p in 𝓝 (atLabel s y), Smooth q (F p) := by
  obtain ⟨κ,H,sp⟩ := common_spectrum
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), Y*(2*ε^50)+R*ε < κ :=
    (show ContinuousAt (fun x : ℝ => Y*(2*x^50)+R*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using sp.pos)
  have short : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε^33 < 1/4 :=
    (show ContinuousAt (fun x : ℝ => C*x^33) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds small,
    eventually_nhdsWithin_of_eventually_nhds short] with ε he hs₁ hs₂
  change 0 < ε at he
  intro P u q f t₀ s A d y w i z F fee hw hs row eq field start close disk cuts reg
  have hF : ContDiff ℝ ∞ F := entranceClock_smooth t₀ ε (torusProfile_smooth z d w)
  have test (r : ℝ) (hr : r ∈ Icc 0 s) :=
    cuts z d w fee hw r ⟨hr.1,hr.2.trans hs.2⟩ q eq field start
      (fun l hl => reg l (Icc_subset_Icc_right hr.2 hl))
  have drift := pulled_args_move (F := F) (q := q) (y := y) hs.1.le Y
    (fun r hr => (reg r hr).packed.comp _ hF.contDiffAt)
    (fun r hr => ((test r hr).2 [none] (by decide) hm).1)
  have init : F (atLabel 0 y) = atLabel t₀ y := entranceClock_zero _ _ _ _
  rw [init] at drift
  have room : dist (q.args (F (atLabel s y))) (MHD.rest,0) < κ :=
    (dist_triangle _ (q.args (atLabel t₀ y)) _).trans_lt
      ((add_le_add (drift.trans (mul_le_mul_of_nonneg_left hs.2 hY)) close).trans_lt hs₁)
  have motion : C*ε^41 < ε^8/4 := by
    have val := mul_lt_mul_of_pos_right hs₂ (pow_pos he 8)
    rw [mul_assoc,← pow_add,show (33:ℕ)+8 = 41 by decide] at val
    exact val.trans_eq (by ring)
  have move := (test s (right_mem_Icc.mpr hs.1.le)).1.trans_lt motion
  have chart := reg s (right_mem_Icc.mpr hs.1.le)
  apply hF.continuous.continuousAt.tendsto.eventually
  apply sp.open_at row chart room
  obtain ⟨t,ht,hit⟩ := clock_inside z he fee hw hs t₀ y
  change F (atLabel s y) = atLabel t y at hit
  change |q.Φ (F (atLabel s y))-f.Φ (atLabel t₀ y)| < ε^8/4 at move
  rw [hit] at move ⊢
  exact disk.around_ray field ht move

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.neighboring_interior
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.open_wall_threshold
