import MHDFourCusp.TiltedRestart27Closure
import MHDFourCusp.GeneralPencilFlat
import MHDFourCusp.GeneralPencilMotion

/-!
# Joint convergence of the measured closed strips and the terminal minimizing label
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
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
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open PressureWord.Top.Joint.Fiber.Roof (anchored_position late_strip late_derivatives)

theorem strip_closure_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ → ∃ C ≥ (0:ℝ),
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ τ x : ℝ} {T X₀ : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
      (∀ j z n, n ≤ 11 →
        ‖iteratedFDeriv ℝ n (fun y => t₀+S j y-τ) z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ n (fun y => label (Y j y)-x) z‖ ≤ ε^16) →
      t₀+ε^50/2 ≤ T 0 →
      (∀ z, Tendsto (fun j => t₀+S j z) along (𝓝 (T z))) →
      (∀ z, Tendsto (fun j => label (Y j z)) along (𝓝 (X₀ z))) →
      let r := ε^8
      let δ := ε^50/16
      let W := closedStrip (-r) r δ
      let φ := fun j => attach (S j) (h j).position
      let f := fun j => attach (S j) (h j).field
      let g := fun j => attach (S j) (fderiv ℝ (h j).field)
      let a := fun j => (h j).label
      let Φ := value φ
      let F := value f
      let G := value g
      let L := value a
      (∀ᶠ j in along, δ ≤ S j 0/4 ∧ ContDiffOn ℝ 10 (g j) W ∧
        ∀ y ∈ W, ∀ n ≤ 10, ‖iteratedFDerivWithin ℝ n (g j) W y‖ ≤ C) ∧
      ContDiffOn ℝ 10 Φ W ∧ ContDiffOn ℝ 10 F W ∧ ContDiffOn ℝ 10 G W ∧
      (∀ y ∈ W, ∀ v : ℕ → X, Tendsto v along (𝓝[W] y) →
        Tendsto (fun j => φ j (v j)) along (𝓝 (Φ y)) ∧
        Tendsto (fun j => f j (v j)) along (𝓝 (F y)) ∧
        Tendsto (fun j => g j (v j)) along (𝓝 (G y)) ∧
        ∀ n ≤ 10,
          Tendsto (fun j => iteratedFDerivWithin ℝ n (φ j) W (v j))
            along (𝓝 (iteratedFDerivWithin ℝ n Φ W y)) ∧
          Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) W (v j))
            along (𝓝 (iteratedFDerivWithin ℝ n F W y)) ∧
          Tendsto (fun j => iteratedFDerivWithin ℝ n (g j) W (v j))
            along (𝓝 (iteratedFDerivWithin ℝ n G W y))) ∧
      ∀ z, |L z| ≤ ε^25 ∧ L z ∈ Ioo (-r) r ∧
        Tendsto (fun j => (0,z,a j z)) along (𝓝[W] (0,z,L z)) ∧
        Φ (0,z,L z) = X₀ z ∧
        Tendsto (fun j => (h j).terminalState z) along (𝓝 (F (0,z,L z))) := by
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), ε^6 < b.Δ :=
    (show ContinuousAt (fun ε : ℝ => ε^6) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using b.hΔ)
  have init : ∀ᶠ ε : ℝ in 𝓝 0, M*ε < R₀/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos hR₀)
  filter_upwards [b.flat_all_at i hk M (H₀ := H₀) hR₀,b.anchor_at i hR₀ hH₀,
    init.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one,
    tiny.filter_mono nhdsWithin_le_nhds] with ε parts motion init₀ he small e₀ U₀ branch
  obtain ⟨C,hC,cost⟩ := parts branch
  refine ⟨C,hC,?_⟩
  intro ξ d q l u ρ κ c A S Y t₀ τ x T X₀ h start src fee time clock pos
  intro r δ W φ f g a Φ F G L
  have hp := he.1
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : ε^25 < r := pow_lt_pow_right_of_lt_one₀ hp he.2 (by decide)
  have labels (j z) : |a j z| ≤ ε^25 :=
    (motion (h j) branch (src j).2.2.2.2.2.1 (src j).2.2.2.2.2.2.1 (fun y => ((src j).2.2.2.2.2.2.2 y).trans init₀.le) z).1
  have hold (j z) : a j z ∈ Ioo (-r) r := abs_lt.mp ((labels j z).trans_lt hr)
  have width (j) : r ≤ ρ j := by
    apply le_trans _ (((h j).trial 0).right.trans_eq (src j).2.2.1)
    exact (show r = ε^6*ε^2 by unfold r; ring).trans_le
      (mul_le_mul_of_nonneg_right small.le (sq_nonneg _))
  have late : ∀ᶠ j in along, δ ≤ S j 0/4 := by
    have lo : t₀+ε^50/4 < T 0 := by linarith only [time,pow_pos hp 50]
    filter_upwards [(clock 0).eventually (lt_mem_nhds lo)] with j hj
    change t₀+ε^50/4 < t₀+S j 0 at hj
    unfold δ
    linarith only [hj]
  have all (j : ℕ) (hj : δ ≤ S j 0/4) :=
    cost (h j) start (src j).1 (src j).2.1 (src j).2.2.1 (src j).2.2.2.1 (src j).2.2.2.2.1
      (src j).2.2.2.2.2.1 (src j).2.2.2.2.2.2.1 (src j).2.2.2.2.2.2.2 τ
      (fun z n hn => (fee j z n hn).1) δ r hj (width j)
  let B := ε^16 + |x|
  have anchor (j z) : ∃ b' ∈ Ioo (-r) r, |φ j (0,z,b')| ≤ B := by
    refine ⟨a j z,hold j z,?_⟩
    rw [show φ j (0,z,a j z) = label (Y j z) from (h j).attach_position start z]
    have pin := (fee j z 0 (by decide)).2
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at pin
    have tri := abs_sub_le (label (Y j z)) x 0
    rw [sub_zero,sub_zero] at tri
    exact tri.trans (add_le_add pin le_rfl)
  obtain ⟨fg,lg⟩ := late_derivatives (f := g) (r := r) (τ := δ) hC
    (late.mono fun j hj => (all j hj).2)
  obtain ⟨ff,lf⟩ := late_strip (f := f) (r := r) (τ := δ) hC (late.mono fun j hj =>
    ⟨(all j hj).1.2.1,fun y hy n hn => ((all j hj).1.2.2 y hy n hn).1⟩)
  obtain ⟨fx,lx⟩ := late_strip (f := φ) (r := r) (τ := δ)
    (hC.trans (le_max_left C (B+C*(δ+2*r)))) (late.mono fun j hj =>
      ⟨(all j hj).1.1,anchored_position hC hδ (all j hj).1.1
        (fun y hy n hn => ((all j hj).1.2.2 y hy n hn).2) (anchor j)⟩)
  refine ⟨late.mono (fun j hj => ⟨hj,(all j hj).2.1,(all j hj).2.2.2.1⟩),fx,ff,fg,?_,?_⟩
  · intro y hy v hv
    exact ⟨(lx y hy v hv).1,(lf y hy v hv).1,(lg y hy v hv).1,fun n hn =>
      ⟨(lx y hy v hv).2 n hn,(lf y hy v hv).2 n hn,(lg y hy v hv).2 n hn⟩⟩
  intro z
  have llim := bounded a z (C := ε^25)
    (Eventually.of_forall fun j => by rw [Real.norm_eq_abs]; exact labels j z)
  have bnd : |L z| ≤ ε^25 := le_of_tendsto llim.abs (Eventually.of_forall fun j => labels j z)
  have ins : L z ∈ Ioo (-r) r := abs_lt.mp (bnd.trans_lt hr)
  let v := fun j => ((0,z,a j z) : X)
  let y := ((0,z,L z) : X)
  have top : (0:ℝ) ∈ Ioc (-δ) 0 := ⟨neg_lt_zero.mpr hδ,le_rfl⟩
  have inside : y ∈ W := ⟨top,ins⟩
  have moving : Tendsto v along (𝓝[W] y) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds llim),
      Eventually.of_forall fun j => ⟨top,hold j z⟩⟩
  exact ⟨bnd,ins,moving,tendsto_nhds_unique (lx y inside v moving).1
    ((pos z).congr' (Eventually.of_forall fun j => ((h j).attach_position start z).symm)),
    (lf y inside v moving).1.congr' (Eventually.of_forall fun j => (h j).attach_field z)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_closure_at
