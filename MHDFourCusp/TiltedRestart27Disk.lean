import MHDFourCusp.TiltedChartWallSection
import MHDFourCusp.TiltedCollarDisk

/-!
# The angular cells of a real physical disk on a fixed old chart

The estimates are on the solution of the original development, even
when the incoming chart uses a globally periodic representative. We
sample the two genuine disks at all heights used in the cutoff. The
cutoff height is allowed to differ from the time of the pressure section.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullBoundary
open Cartesian (time spaceProj)
open FullAtlas (Y)
open PressureRows (Chart)
open PressureWord (Word jet jet_congr)
open PressureWord.Top.Joint.Fiber (atLabel)
open PressureWord.Top.Joint.Fiber.CollarInverse (imagePoint_zero imagePoint_succ)
open PressureWord.Top.Joint.Collar (Interior foot)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q : Chart}
    {ε v x κ η ρ A t t₀ : ℝ} {y : Y 2} {m : ℕ}

theorem atLabel_angle (t v : ℝ) (y : Y 2) :
    atLabel t (Fin.cases v y) = FullAtlas.event t v y := by
  funext j
  cases j with
  | none => simp [atLabel,FullAtlas.event,FullAtlas.liftY,Divergence.dt,Cartesian.e,
      Cartesian.spatial]
  | some j => cases j using Fin.cases <;>
      simp [atLabel,FullAtlas.event,FullAtlas.liftY,Divergence.dt,Cartesian.e,Cartesian.spatial]

private theorem foot_distance (q : Chart) (t₀ t x v : ℝ) (y : Y 2)
    {r : ℝ} (hx : |x-q.Φ (FullAtlas.event t₀ v y)| ≤ r) :
    ‖spaceProj 2 (FullAtlas.event t x y)-foot q t₀ (Fin.cases v y)‖ ≤ r := by
  have hr := (abs_nonneg _).trans hx
  rw [← atLabel_angle,PressureWord.Top.Joint.Collar.projected,pi_norm_le_iff_of_nonneg hr]
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [Pi.sub_apply,foot,imagePoint_zero,Function.comp_apply,atLabel_angle,Real.norm_eq_abs]
    exact hx
  | succ j =>
    rw [Pi.sub_apply,foot,imagePoint_succ]
    change ‖y j - y j‖ ≤ r
    rwa [sub_self,norm_zero]

/-- Every word is transferred by equality of germs on the original
domain. The equality at the single evaluation point would not suffice. -/
theorem disk_sample (ht₀ : 0 < t₀) (agree : ∀ p ∈ u.dom, q.u p = u.sol p)
    (ht : t ∈ Icc t₀ (t₀+6*ε^50))
    (disk : Interior u q.u t₀ (ε^8/4) (6*ε^50) ε A m (foot q t₀ (Fin.cases v y)))
    (hx : |x-q.Φ (FullAtlas.event t₀ v y)| ≤ ε^8/4) :
    let p := FullAtlas.event t x y
    p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
      ∀ β : Word, β.length ≤ m → ‖jet β u.sol p‖ ≤ A/ε^(8*β.length) := by
  intro p
  have timeeq : time 2 p = t := FullAtlas.time_event _ _ _
  obtain ⟨inside,hs,_,words⟩ := disk p (by rw [timeeq]; exact ht.1)
    (by rw [timeeq]; linarith only [ht.2]) (foot_distance _ _ _ _ _ _ hx)
  have eq : q.u =ᶠ[𝓝 p] u.sol := by
    filter_upwards [u.nhds_of_pos inside ((ht₀.trans_le ht.1).trans_eq timeeq.symm)]
      with z hz using agree z hz
  refine ⟨inside,hs.congr_of_eventuallyEq eq.symm,?_⟩
  intro β hb
  rw [← (jet_congr eq β).eq_of_nhds]
  exact words β hb

/-- For a fixed amplitude the sixth-order physical budget is finite.
The small state radius comes from the real patch, before taking words. -/
theorem disk_trace (ht₀ : 0 < t₀) (agree : ∀ p ∈ u.dom, q.u p = u.sol p)
    (ht : t ∈ Icc t₀ (t₀+6*ε^50)) (hη : η ≤ ρ) (hm : 6 ≤ m)
    (he : ε ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A)
    (disk : Interior u q.u t₀ (ε^8/4) (6*ε^50) ε A m (foot q t₀ (Fin.cases v y)))
    (close : ∀ p, t₀ ≤ time 2 p → time 2 p-t₀ ≤ 6*ε^50 →
      ‖spaceProj 2 p-foot q t₀ (Fin.cases v y)‖ ≤ ε^8/4 → q.u p ∈ Metric.ball rest η)
    (hx : |x-q.Φ (FullAtlas.event t₀ v y)| ≤ ε^8/4) :
    let p := FullAtlas.event t x y
    p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧ ContDiffAt ℝ ∞ u.sol p ∧
      ∀ β : Word, β.length ≤ 6 → ‖jet β u.sol p‖ ≤ A/ε^48 := by
  intro p
  obtain ⟨inside,reg,words⟩ := disk_sample ht₀ agree ht disk hx
  have timeeq : time 2 p = t := FullAtlas.time_event _ _ _
  refine ⟨inside,?_,reg,?_⟩
  · rw [← agree _ inside]
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp
      (close p (by rw [timeeq]; exact ht.1) (by rw [timeeq]; linarith only [ht.2])
        (foot_distance _ _ _ _ _ _ hx))).le.trans hη)
  · intro β hb
    have hpos := he.1
    exact (words β (hb.trans hm)).trans (div_le_div_of_nonneg_left hA (by positivity)
      (pow_le_pow_of_le_one hpos.le he.2 (by omega)))

/-- The fixed wall bracket, the entire active support of the old cut,
and the two end margins use only the two entrance disks. -/
theorem disk_wall_threshold (i : Family) (A D κ : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hκ : 0 < κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} (u : Development P) (q Q : Chart)
      (t₀ t a b c l r η ρ : ℝ) (y : Y 2) (m : ℕ),
      0 < t₀ → t ∈ Icc t₀ (t₀+6*ε^50) → a < b → η ≤ ρ → 6 ≤ m →
      (∀ p ∈ u.dom, q.u p = u.sol p) → Q.e.ℓ = Pressure.row (ε * Pressure.slope i) →
      (∀ v ∈ Icc a b, let p := FullAtlas.event t v y
        Q.Valid p ∧ Q.u =ᶠ[𝓝 (Q.graph p)] u.sol ∧ Q.e.ℓ (Q.U p) = v+c ∧ Q.J p ≤ 1 ∧
        dist (Q.U p) rest ≤ κ/2 ∧ ‖fun j => Q.K j p‖ ≤ κ/2) →
      (∀ v w, (v = a ∧ w = l) ∨ (v = b ∧ w = r) →
        |q.Φ (FullAtlas.event t₀ v y)-w| ≤ D*ε^26 ∧
        |Q.Φ (FullAtlas.event t v y)-q.Φ (FullAtlas.event t₀ v y)| ≤ D*ε^41 ∧
        Interior u q.u t₀ (ε^8/4) (6*ε^50) ε A m (foot q t₀ (Fin.cases v y)) ∧
        ∀ p, t₀ ≤ time 2 p → time 2 p-t₀ ≤ 6*ε^50 →
          ‖spaceProj 2 p-foot q t₀ (Fin.cases v y)‖ ≤ ε^8/4 → q.u p ∈ Metric.ball rest η) →
      let W := (ε^8/2)/8
      FixedSection Q u.sol t y a b c l r W κ ε ∧
      |Q.Φ (FullAtlas.event t a y)-l| ≤ W ∧ |Q.Φ (FullAtlas.event t b y)-r| ≤ W ∧
      ∀ τ ∈ Icc t₀ (t₀+6*ε^50), ∀ x, |x-l| ≤ W ∨ |x-r| ≤ W →
        let p := FullAtlas.event τ x y
        p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧ ContDiffAt ℝ ∞ u.sol p ∧
          ∀ β : Word, β.length ≤ 6 → ‖jet β u.sol p‖ ≤ A/ε^48 := by
  filter_upwards [section_threshold i A D κ hA hD hκ,wall_threshold 0 κ D hκ]
    with ε make limits
  obtain ⟨he,he₁,hw,hDε,_⟩ := limits
  intro P u q Q t₀ t a b c l r η ρ y m h₀ ht hab hη hm agree row core ends W
  obtain ⟨hl,hl',left,closeL⟩ := ends a l (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨hr,hr',right,closeR⟩ := ends b r (Or.inr ⟨rfl,rfl⟩)
  let L := q.Φ (FullAtlas.event t₀ a y)
  let R := q.Φ (FullAtlas.event t₀ b y)
  have shift : D*ε^26 ≤ ε^20/2 := by
    linarith only [hDε,mul_nonneg hD (pow_nonneg he.le 41)]
  have small : D*ε^26+D*ε^41 ≤ W := by
    unfold W
    linarith only [hDε,hw,pow_pos he 8]
  have radius : (ε^8/2)/2 = ε^8/4 := by ring
  refine ⟨make Q u.sol t y a b c l r L R (ε^8/2) le_rfl hab row hl hr hl' hr' core ?_,
    (abs_sub_le _ L _).trans ((add_le_add hl' hl).trans ((add_comm _ _).le.trans small)),
    (abs_sub_le _ R _).trans ((add_le_add hr' hr).trans ((add_comm _ _).le.trans small)),?_⟩
  · intro x hx
    rw [radius] at hx
    have words : ContDiffAt ℝ ∞ u.sol (FullAtlas.event t x y) ∧
        ∀ β : Word, β.length ≤ m → ‖jet β u.sol (FullAtlas.event t x y)‖ ≤ A/ε^(8*β.length) := by
      rcases hx with hx|hx
      · exact (disk_sample h₀ agree ht left hx).2
      · exact (disk_sample h₀ agree ht right hx).2
    exact ⟨words.1.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top),
      fun β _ hb => words.2 β (by omega)⟩
  · intro τ hτ x hx
    rcases hx with hx|hx
    · exact disk_trace h₀ agree hτ hη hm ⟨he,he₁⟩ hA left closeL
        ((inside_cylinder (scale := ε^8/2) le_rfl hw (hl.trans shift) hx).trans_eq radius)
    · exact disk_trace h₀ agree hτ hη hm ⟨he,he₁⟩ hA right closeR
        ((inside_cylinder (scale := ε^8/2) le_rfl hw (hr.trans shift) hx).trans_eq radius)

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.disk_sample
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.disk_trace
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.disk_wall_threshold
