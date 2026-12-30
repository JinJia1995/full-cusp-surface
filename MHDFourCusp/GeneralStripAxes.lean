import MHDFourCusp.TiltedRestart27ClockMap
import MHDFourCusp.GeneralStripContinuity
import MHDFourCusp.GeneralPencilNear

/-!
# Differential identities on the entire strip, including the terminal face
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber (pressureArgs)
open PressureWord.Top.Joint.Fiber.Roof (place below unique_closed open_sub_closed
  down down_limit down_open)
open PressureWord.Top.Joint.Fiber.Lifted (row readArgs)

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem strip_axes_at (b : Budget) (i : Family) (k M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point} {t₀ : ℝ} {T : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
      (∀ z, Tendsto (fun j => fderiv ℝ (S j) z) along (𝓝 (fderiv ℝ T z))) →
      let r := ε^8
      let δ := ε^50/16
      let W := closedStrip (-r) r δ
      let φ := fun j => attach (S j) (h j).position
      let f := fun j => attach (S j) (h j).field
      let g := fun j => attach (S j) (fderiv ℝ (h j).field)
      let Φ := value φ
      let F := value f
      let G := value g
      (∀ᶠ j in along, δ ≤ S j 0/4) →
      ContDiffOn ℝ 10 Φ W → ContDiffOn ℝ 10 F W → ContDiffOn ℝ 10 G W →
      (∀ y ∈ W, Tendsto (fun j => f j y) along (𝓝 (F y)) ∧
        Tendsto (fun j => g j y) along (𝓝 (G y)) ∧
        Tendsto (fun j => fderivWithin ℝ (φ j) W y) along (𝓝 (fderivWithin ℝ Φ W y)) ∧
        Tendsto (fun j => fderivWithin ℝ (f j) W y) along (𝓝 (fderivWithin ℝ F W y))) →
      ∀ y ∈ W, dist (pressureArgs (F y)) (U₀,0) ≤ (1+M)*ε ∧
        ∀ p, fderivWithin ℝ Φ W y p = row (e₀.scaled ε) (F y) (shiftRate T y.2.1 p) ∧
          fderivWithin ℝ F W y p = G y (shiftRate T y.2.1 p) := by
  obtain ⟨B,hB,live⟩ := b.field_bounds i
  have tiny : ∀ᶠ ε : ℝ in 𝓝 0, ε^6 < b.Δ :=
    (show ContinuousAt (fun e : ℝ => e^6) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using b.hΔ)
  filter_upwards [live,b.near_arguments_at i M,b.time_c1 i,row_continuous_at M (H := H₀) hR₀,
    tiny.filter_mono nhdsWithin_le_nhds] with ε smooth near c1 rowOK fee e₀ U₀ branch
  intro ξ d q l u ρ κ c A S Y t₀ T h start src clocks
  intro r δ W φ f g Φ F G late sx sf sg limits
  let U := openStrip (-r) r δ
  have rad : r ≤ b.Δ*ε^2 := (show r = ε^6*ε^2 by unfold r; ring).trans_le
    (mul_le_mul_of_nonneg_right fee.le (sq_nonneg _))
  let D := fderivWithin ℝ Φ W
  let P := fderivWithin ℝ F W
  let R := row (e₀.scaled ε)
  let cost := (1+M)*ε
  have inner (y) (hy : y ∈ U) :
      dist (pressureArgs (F y)) (U₀,0) ≤ cost ∧
      ∀ p, D y p = R (F y) (shiftRate T y.2.1 p) ∧
        P y p = G y (shiftRate T y.2.1 p) := by
    have inside := open_sub_closed _ _ _ hy
    obtain ⟨lf,lg,lx,ld⟩ := limits y inside
    have read : ∀ᶠ j in along, dist (pressureArgs (f j y)) (U₀,0) ≤ cost ∧
        ∀ p, fderivWithin ℝ (φ j) W y p = R (f j y) (shiftRate (S j) y.2.1 p) ∧
          fderivWithin ℝ (f j) W y p = g j y (shiftRate (S j) y.2.1 p) := by
      filter_upwards [late] with j hj
      obtain ⟨hr,left,right,lo,up,test,eq,init⟩ := src j
      have reg := (c1 (h j) lo up).1
      let d' := (h j).trial 0
      have mem : place (S j) y ∈ below (S j) (l j 0) (u j 0) :=
        PressureWord.Top.Joint.Fiber.Roof.place_mem (h j).floor
          ⟨⟨(neg_le_neg hj).trans_lt hy.1.1,hy.1.2⟩,d'.left.trans_lt
            ((neg_le_neg rad).trans_lt hy.2.1),hy.2.2.trans_le (rad.trans d'.right)⟩
      have hx := (h j).position_deriv start lo up reg.continuous mem
      rw [eq] at hx
      have hf := (smooth (h j) start hr left right lo up _ mem).1
      have hf' : f j y = (h j).field (place (S j) y) := if_pos hy.1.2
      have hg' : g j y = fderiv ℝ (h j).field (place (S j) y) := if_pos hy.1.2
      rw [hf',hg']
      exact ⟨near (h j) start test init _ mem,fun p =>
        ⟨attach_axis reg hy hx p,attach_axis reg hy (hf.differentiableAt (by simp)).hasFDerivAt p⟩⟩
    have arg : Tendsto (fun j => pressureArgs (f j y)) along (𝓝 (pressureArgs (F y))) :=
      readArgs.continuous.continuousAt.tendsto.comp lf
    have loc := le_of_tendsto (arg.dist (tendsto_const_nhds (x := (U₀,0))))
      (read.mono fun j hj => hj.1)
    have lr : Tendsto (fun j => R (f j y)) along (𝓝 (R (F y))) :=
      (rowOK branch _ loc).tendsto.comp lf
    refine ⟨loc,?_⟩
    intro p
    have axis := phase_limit (y := y) (clocks y.2.1) p
    exact ⟨tendsto_nhds_unique (lx.eval_const p) ((apply_limit lr axis).congr'
      (read.mono fun j hj => (hj.2 p).1.symm)),
      tendsto_nhds_unique (ld.eval_const p) ((apply_limit lg axis).congr'
        (read.mono fun j hj => (hj.2 p).2.symm))⟩
  intro y hy
  have path := down_open hy
  have step : Tendsto (fun s : ℝ => ((y.1+s,y.2) : X)) (𝓝[<] (0:ℝ)) (𝓝[W] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨down_limit y,path.mono fun _ hp => open_sub_closed (-r) r δ hp⟩
  have field := (sf.continuousOn _ hy).tendsto.comp step
  have arg := readArgs.continuous.continuousAt.tendsto.comp field
  have loc : dist (pressureArgs (F y)) (U₀,0) ≤ cost :=
    le_of_tendsto (arg.dist (tendsto_const_nhds (x := (U₀,0))))
      (path.mono fun s hs => (inner _ hs).1)
  have lr := (rowOK branch _ loc).tendsto.comp field
  have lg := (sg.continuousOn _ hy).tendsto.comp step
  have lx := (sx.continuousOn_fderivWithin (unique_closed _ _ _) (by decide) _ hy).tendsto.comp step
  have ld := (sf.continuousOn_fderivWithin (unique_closed _ _ _) (by decide) _ hy).tendsto.comp step
  refine ⟨loc,?_⟩
  intro p
  let v := shiftRate T y.2.1 p
  exact ⟨tendsto_nhds_unique (lx.eval_const p)
    ((lr.eval_const v).congr' (path.mono fun s hs => ((inner _ hs).2 p).1.symm)),
    tendsto_nhds_unique (ld.eval_const p)
      ((lg.eval_const v).congr' (path.mono fun s hs => ((inner _ hs).2 p).2.symm))⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_axes_at
