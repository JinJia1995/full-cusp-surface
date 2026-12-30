import MHDFourCusp.TiltedPositiveClockJets
import MHDFourCusp.CollarPressureWords
import MHDFourCusp.TiltedAffineMixed

/-! Positive position words on an exterior cut are ordinary pressure
pullbacks. Centering the Cartesian position at each sample eliminates
any requirement that the positions of the cells be bounded. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open PressureRows (Chart Eigen Args D label)
open scoped ContDiff Topology

private theorem step_const_real (i : Index) (a : ℝ) :
    step i (fun _ : Point => a) = fun _ => 0 := by
  funext y
  simp [step, Chain.directional]

private theorem centered_cartesian {S : Type} (x : S → Point) (N : ℕ) :
    SmoothJetBound x N (fun p (y : Point) => label y - label (x p)) := by
  refine ⟨fun p => label.contDiff.contDiffAt.sub contDiffAt_const, ?_⟩
  intro α _
  cases α with
  | nil =>
    exact ⟨0, le_rfl, fun p => by
      change ‖label (x p) - label (x p)‖ ≤ 0
      simp⟩
  | cons i α =>
    have he (p : S) :
        step i (fun y : Point => label y - label (x p)) =
          fun _ => label (Cartesian.e i) := by
      funext y
      exact DFunLike.congr_fun (label.hasFDerivAt.sub_const (label (x p))).fderiv _
    exact ((SmoothJetBound.const (z := x) (N := α.length) (label (Cartesian.e i))).2
      α le_rfl).congr (fun p => by rw [jet_cons, he p])

theorem exterior_centered_position_words
    {S : Type} {q : S → Chart} {z : S → Point} {ε : S → ℝ}
    {e : Eigen} {N : ℕ} {d : ℝ} (hd : 0 < d)
    (hE : ∀ p, (q p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (q p) (z p))
    (hf : ∀ p, d ≤ (q p).normalLabel ((q p).graph (z p)))
    (hF : SmoothJetBound (fun p => (q p).graph (z p)) (N+1)
      (fun p => Chart.normalizedState (ε p) (q p).u)) :
    SmoothJetBound z N (fun p y => (q p).Φ y - (q p).Φ (z p)) := by
  let x := fun p => (q p).graph (z p)
  let F := fun p => Chart.normalizedState (ε p) (q p).u
  let A := fun p y => (q p).normalLabel y
  have near (p : S) : ∀ᶠ y in 𝓝 (x p), DifferentiableAt ℝ (q p).u y :=
    (((hS p).physical.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt le_rfl
  have hA : SmoothJetBound x N A := ((hF.diff (some 0)).linear e.ℓ).germ (fun p =>
    (near p).mono fun y hy => Chart.normalLabel_scaled (hE p) hy)
  obtain ⟨M,hM,hAt⟩ := hA.2 [] (by simp)
  have hr (p : S) : A p (x p) ∈ Icc d M := by
    have h₁ : d ≤ A p (x p) := hf p
    have h₂ : ‖A p (x p)‖ ≤ M := hAt p
    rw [Real.norm_eq_abs,abs_of_nonneg (hd.le.trans h₁)] at h₂
    exact ⟨h₁,h₂⟩
  have hInv := hA.inv hd hr
  have hSlope (i : Index) :
      SmoothJetBound x N (fun p => (q p).graphSlope (Cartesian.e i)) := by
    let a := Cartesian.e i
    have hNum : SmoothJetBound x N (fun p y => label a-e.ℓ (D a (F p) y)) :=
      (SmoothJetBound.const (label a)).sub ((hF.diff i).linear e.ℓ)
    apply (hInv.smul hNum).germ
    intro p
    filter_upwards [near p] with y hy
    rw [Chart.graphSlope_scaled (hE p) hy,smul_eq_mul,div_eq_mul_inv,
      ← Chart.normalLabel_scaled (hE p) hy,mul_comm]
  have hΦ (p : S) : ContDiffAt ℝ ∞ (q p).Φ (z p) := (hS p).graph
  refine ⟨fun p => (hΦ p).sub contDiffAt_const, ?_⟩
  intro α hα
  let f := fun p (y : Point) => label y-label (x p)
  refine (pullWord_bound q hSlope (centered_cartesian x N) α hα).congr ?_
  intro p
  have he (y : Point) : label ((q p).graph y) = (q p).Φ y := by
    simp [Chart.graph, smul_eq_mul]
  have hg : f p ∘ (q p).graph = fun y => (q p).Φ y-(q p).Φ (z p) := by
    ext y
    exact congrArg₂ (·-·) (he y) (he (z p))
  exact (Chart.pullWord_eq (hS p).valid_germ (hS p).physical
    (f := f p) ((centered_cartesian x N).1 p) α).symm.trans
    (congrArg (fun F : Point → ℝ => jet α F (z p)) hg)

theorem exterior_tilted_position_words
    {S : Type} {q : S → Chart} {x : S → Point} {ε : S → ℝ}
    {e : Eigen} {N : ℕ} {d : ℝ}
    (t : S → Point →L[ℝ] ℝ) (d₀ : S → Point) (g : S → Point → ℝ)
    (hd : 0 < d) (hE : ∀ p, (q p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (q p) (affineClock (t p) (d₀ p) (g p) (x p)))
    (hJ : ∀ p, d ≤ (q p).normalLabel ((q p).graph (affineClock (t p) (d₀ p) (g p) (x p))))
    (hF : SmoothJetBound (fun p => (q p).graph (affineClock (t p) (d₀ p) (g p) (x p))) (N+1)
      (fun p => Chart.normalizedState (ε p) (q p).u))
    (hclock : PositiveJetBound x N (fun p => affineClock (t p) (d₀ p) (g p))) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, 0 < α.length → α.length ≤ N →
      ∀ p, ‖jet α ((q p).Φ ∘ affineClock (t p) (d₀ p) (g p)) (x p)‖ ≤ C := by
  let F := fun p => affineClock (t p) (d₀ p) (g p)
  have h := (exterior_centered_position_words hd hE hS hJ hF).pull_clock_positive hclock
  obtain ⟨C,hC,hAll⟩ := h.all_words
  refine ⟨C,hC,fun α ha hN p => ?_⟩
  have hsm : ContDiffAt ℝ ∞ (fun y => (q p).Φ (F p y)) (x p) :=
    (hS p).graph.comp (x p) (hclock.1 p)
  have he : jet α (fun y => (q p).Φ (F p y) - (q p).Φ (F p (x p))) (x p) =
      jet α ((q p).Φ ∘ F p) (x p) := by
    cases α with
    | nil => simp at ha
    | cons i α =>
      calc
        _ = jet (i::α) (fun y => (q p).Φ (F p y)) (x p) +
            jet (i::α) (fun _ : Point => -(q p).Φ (F p (x p))) (x p) := by
          simp only [sub_eq_add_neg]
          exact jet_add hsm contDiffAt_const _
        _ = _ := by
          rw [jet_cons i α (fun _ : Point => -(q p).Φ (F p (x p))),
            step_const_real, jet_zero, add_zero]
          rfl
  exact (congrArg norm he.symm).le.trans (hAll α hN p)

/-- Positive clock jets suffice even when the physical time or the
position of the center varies without a uniform absolute bound. -/
theorem tilted_exterior_pressure_words_positive_clock {S : Type} {q : S → Chart}
    {x : S → Point} {ε : S → ℝ} {e : Eigen} {K : Set Args} {N : ℕ} {d : ℝ}
    (t : S → Point →L[ℝ] ℝ) (d₀ : S → Point) (g : S → Point → ℝ)
    (hd : 0 < d) (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ha : ∀ p, ε p ∈ Set.Ioc (0:ℝ) 1) (hE : ∀ p, (q p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (q p) (affineClock (t p) (d₀ p) (g p) (x p)))
    (harg : ∀ p, (q p).args (affineClock (t p) (d₀ p) (g p) (x p)) ∈ K)
    (hJ : ∀ p, d ≤ (q p).normalLabel ((q p).graph (affineClock (t p) (d₀ p) (g p) (x p))))
    (hF : SmoothJetBound (fun p => (q p).graph (affineClock (t p) (d₀ p) (g p) (x p))) (N+1)
      (fun p => Chart.normalizedState (ε p) (q p).u))
    (hclock : PositiveJetBound x N (fun p => affineClock (t p) (d₀ p) (g p))) :
    SmoothJetBound x N (fun p => state (q p) ∘ affineClock (t p) (d₀ p) (g p)) := by
  obtain ⟨C,hC,hN⟩ := exterior_pressure_words_with_floor hd hK he ha hE hS harg hJ hF
  have hW : SmoothJetBound (fun p => affineClock (t p) (d₀ p) (g p) (x p)) N
      (fun p => state (q p)) :=
    ⟨fun p => (hS p).packed,fun α hα => ⟨C,hC,hN α hα⟩⟩
  exact hW.pull_clock_positive hclock

end MHDFourCusp.MHD.PressureWord.Ordinary
