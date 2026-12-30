import MHDFourCusp.TiltedRestart27Closure
import MHDFourCusp.TiltedRestart27TerminalShape

/-!
# Selection and ten angular derivatives of the limiting pressure label

The selected angular support may depend on the regularization.
We differentiate its terminal normal stationarity equation after
passing to the common closed strip. Positivity of its normal
derivative holds everywhere on that strip's top face.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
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
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber.Roof (Base slab implicit_center)
open PressureWord.Top.Joint (clockFactor fastFactor)

theorem strip_label (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ C ≥ (0:ℝ),
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ τ x : ℝ} {T X₀ : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε)) →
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
      ((∀ᶠ j in along, δ ≤ S j 0/4 ∧ ContDiffOn ℝ 10 (g j) W ∧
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
      (∀ z, |L z| ≤ ε^25 ∧ L z ∈ Ioo (-r) r ∧
        Tendsto (fun j => (0,z,a j z)) along (𝓝[W] (0,z,L z)) ∧
        Φ (0,z,L z) = X₀ z ∧
        Tendsto (fun j => (h j).terminalState z) along (𝓝 (F (0,z,L z))))) ∧
      (ContDiff ℝ 10 L ∧
      (∀ x ∈ slab (-r) r, k ≤ fderiv ℝ (slopeJ G) x (0,1)) ∧
      ∀ z, let b₀ := L z
           let D₀ := G (0,z,b₀)
           let rate := -(D₀ et).2.1.1
           let β := fderiv ℝ (slopeJ G) (z,b₀) (0,1)/6
           (D₀ ea).2.1.1 = 0 ∧
           Tendsto (fun j => (h j).betaStar z) along (𝓝 β) ∧
           Tendsto (fun j => (h j).dStar z) along (𝓝 rate) ∧
           clockFactor i*ε ≤ rate ∧ rate ≤ fastFactor i*ε) := by
  have tiny : ∀ᶠ ε : ℝ in 𝓝 0, ε^6 < b.Δ :=
    (show ContinuousAt (fun e : ℝ => e^6) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using b.hΔ)
  filter_upwards [strip_closure b i hk M,b.terminal_shape i hk,self_mem_nhdsWithin,
    tiny.filter_mono nhdsWithin_le_nhds] with ε strip shape he fee
  change 0 < ε at he
  obtain ⟨C,hC,start⟩ := strip
  refine ⟨C,hC,?_⟩
  intro ξ d q l u ρ κ c A S Y t₀ τ x T X₀ h pos src measured time clock location
  intro r δ W φ f g a Φ F G L
  have closed := start h (ρ := ρ) (c := c) (A := A) (τ := τ) (x := x) (T := T)
    (X₀ := X₀) pos src measured time clock location
  refine ⟨closed,?_⟩
  obtain ⟨ready,_,_,regular,lim,mark⟩ := closed
  have hδ : 0 < δ := by unfold δ; positivity
  have onTop (j : ℕ) :=
    shape (h j) pos (src j).1 (src j).2.1 (src j).2.2.1 (src j).2.2.2.1 (src j).2.2.2.2.1
      (src j).2.2.2.2.2.1
  have rad : r ≤ b.Δ*ε^2 := (show r = ε^6*ε^2 by unfold r; ring).trans_le
    (mul_le_mul_of_nonneg_right fee.le (sq_nonneg _))
  have good : ∀ᶠ j in along, ContDiffOn ℝ 10 (g j) W := ready.mono (fun j hj => hj.2.1)
  have bend (y) (hy : y ∈ slab (-r) r) : k ≤ fderiv ℝ (slopeJ G) y (0,1) := by
    have mem : upperFace y ∈ W := upper_maps hδ hy
    have ht : Tendsto (fun _ : ℕ => upperFace y) along (𝓝[W] (upperFace y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => mem⟩
    have der := slope_limit (p := fun _ => y) hδ regular good hy
      (Eventually.of_forall fun _ => hy) ((lim _ mem _ ht).2.2.2 1 (by decide)).2.2
    apply ge_of_tendsto der
    refine Eventually.of_forall fun j => (onTop j).1 y ?_
    let d' := (h j).trial 0
    exact ⟨d'.left.trans_lt ((neg_le_neg rad).trans_lt hy.1),
      hy.2.trans_le (rad.trans d'.right)⟩
  have selected (z : Angles) :
      let y := (z,L z)
      let D₀ := G (upperFace y)
      let rate := -(D₀ et).2.1.1
      let β := fderiv ℝ (slopeJ G) y (0,1)/6
      slopeJ G y = 0 ∧
      Tendsto (fun j => (h j).betaStar z) along (𝓝 β) ∧
      Tendsto (fun j => (h j).dStar z) along (𝓝 rate) ∧
      clockFactor i*ε ≤ rate ∧ rate ≤ fastFactor i*ε := by
    intro y D₀ rate β
    have hy : y ∈ slab (-r) r := (mark z).2.1
    let p := fun j => (z,a j z)
    have path : Tendsto (fun j => upperFace (p j)) along (𝓝[W] (upperFace y)) := (mark z).2.2.1
    have stay : ∀ᶠ j in along, p j ∈ slab (-r) r :=
      (path.eventually eventually_mem_nhdsWithin).mono (fun _ hj => hj.2)
    have hg := (lim _ (upper_maps hδ hy) _ path).2.2
    have curve := slope_limit (p := p) hδ regular good hy stay (hg.2 1 (by decide)).2.2
    have fall : Tendsto (fun j => (h j).dStar z) along (𝓝 rate) := by
      refine (hg.1.eval_const et).snd_nhds.fst_nhds.fst_nhds.neg.congr' ?_
      refine Eventually.of_forall fun j => ?_
      change -((attach (S j) (fderiv ℝ (h j).field) (0,p j) et).2.1.1) = _
      rw [attach,if_neg (lt_irrefl _)]
      rfl
    refine ⟨?_,?_,fall,ge_of_tendsto fall (Eventually.of_forall fun j => ((onTop j).2 z).2.2.1),
      le_of_tendsto fall (Eventually.of_forall fun j => ((onTop j).2 z).2.2.2)⟩
    · exact tendsto_nhds_unique (verticalJ.continuous.continuousAt.tendsto.comp hg.1)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun j => ((onTop j).2 z).1.symm))
    · refine (curve.div_const 6).congr' ?_
      refine Eventually.of_forall fun j => ?_
      change fderiv ℝ (slopeJ (g j)) (p j) (0,1) / 6 = _
      rw [show fderiv ℝ (slopeJ (g j)) (p j) (0,1) = _ from ((onTop j).2 z).2.1]
      ring
  exact ⟨implicit_center (n := 10) (by decide) (slope_smooth hδ regular)
    (fun y hy => hk.trans_le (bend y hy)) (fun z => (mark z).2.1)
      (fun z => (selected z).1),bend,selected⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_label
