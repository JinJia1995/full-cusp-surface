import MHDFourCusp.HighCollarCenteredSlice
import MHDFourCusp.CollarActualRoof
import MHDFourCusp.CollarShortTent

/-! Uniform exterior Cartesian derivatives for the actual arrival,
centered at the plane position of a true exterior entrance label.
All constants precede the amplitude and the candidate trial chart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas Cusp.FullShear
open Cusp.Cartesian (time)
open FullBoundary (Development)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open scoped ContDiff Topology

private theorem short_tent_width {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 3*ε^50 < T ∧ ∀ s c : ℝ, ∀ p : Cartesian.Space 2,
      time 2 p-s ∈ Ioc 0 (2*ε^50) →
      |Cartesian.longitudinal 2 p-c| ≤ r/2 → p ∈ CollarRoof.patchZone s c r (3*ε^50) := by
  have eT : ∀ᶠ ε : ℝ in 𝓝 0, 3*ε^50 < T :=
    (continuousAt_const.mul (continuousAt_id.pow 50)).eventually_lt continuousAt_const
      (by simpa using hT)
  have et : ∀ᶠ ε : ℝ in 𝓝 0, 2*ε^50 < r/4 :=
    (continuousAt_const.mul (continuousAt_id.pow 50)).eventually_lt continuousAt_const
      (by simpa using (show 0 < r/4 by positivity))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds eT,
    eventually_nhdsWithin_of_eventually_nhds et,self_mem_nhdsWithin] with ε hε hsmall hp
  refine ⟨hε,?_⟩
  intro s c p ht hx
  have hεpos : 0 < ε := hp
  have he := pow_pos hεpos 50
  change s < time 2 p ∧ time 2 p < s + min (3*ε^50)
    ((r-|Cartesian.longitudinal 2 p-c|)/2)
  refine ⟨by linarith only [ht.1],?_⟩
  rw [add_min,lt_min_iff]
  constructor <;> linarith only [ht.2,hsmall,hx,he]

set_option maxHeartbeats 1500000 in
theorem cauchy_collar_fixed_width {i : Family} {ρ L V κ H : ℝ}
    (hrS : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (m : ℕ) :
    ∃ Wext > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P n₀ : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t →
      PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ n₀ T U τ x →
      (∃ Z, Regional.Control ε Z V) →
      260 ≤ q → m+9 ≤ N → δ ≤ ρ/4 →
      ∀ s ∈ interior (Times ε τ i), ∀ l, δ/2 ≤ |l| → |l| ≤ δ →
      ∀ p : Cartesian.Space 2,
        time 2 p-s ∈ Ioc 0 (2*ε^50) →
        |Cartesian.longitudinal 2 p-w.Φ (s,l)| ≤ Wext →
        p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧ (∀ α : PressureWord.Word, α.length ≤ m →
          ‖PressureWord.jet α (scaledField ε u.sol) p‖ ≤ C) := by
  obtain ⟨η₀,M₀,hRead⟩ := reading i
  obtain ⟨K,hK,hGerm⟩ := exterior_centered_germs (i := i) (ρ := ρ) (L := L) (V := V) δ hd (m+6)
  obtain ⟨B,hBall,hSpeed⟩ := CollarRoof.common_exterior_ball
  let η := B/2
  have hB : 0 < B := hBall.pos
  have hη : 0 < η := half_pos hB
  have hηB : η ≤ B := by dsimp [η]; linarith only [hB]
  have hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω := fun p hp =>
    (hBall.safe p (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hp).le.trans hηB))).1
  let r₁ := (lo i*δ^3/64)/4
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; exact div_pos (div_pos (mul_pos (lo_pos i) (pow_pos hd 3)) (by norm_num)) (by norm_num)
  have hrWide : 2*r₁ ≤ lo i*δ^3/64 := by
    dsimp only [r₁]; linarith only [mul_nonneg (lo_pos i).le (pow_nonneg hd.le 3)]
  let P := (Aug.physical (E := State) (W := ℝ))
  obtain ⟨a₀,ha₀,_,T₀,hT₀,C,hC,hSolve⟩ := CollarRoof.exterior_smooth_jets_on_greatest
    (K := ‖P‖*K) (A := K) (mul_nonneg (norm_nonneg _) hK) hK hr₁ hη hΩ m
  refine ⟨r₁/2,half_pos hr₁,C,hC,?_⟩
  intro L₀
  have nearBall : ∀ᶠ e : ℝ in 𝓝[>] 0, e/2 + L₀*e ≤ B := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hc : ContinuousAt (fun e : ℝ => e/2+L₀*e) 0 := by fun_prop
    exact (hc.eventually_lt continuousAt_const (by simpa using hB)).mono fun _ h => h.le
  filter_upwards [hGerm,short_tent_width hr₁ hT₀,
    Ioo_mem_nhdsGT ha₀,Ioo_mem_nhdsGT zero_lt_one,nearBall,eventually_small ρ L hrS.pos hRead]
    with ε hG htent he₀ he hsmall hCoeff
  intro D r R F ζ B₀ m₀ N q p₀ pPow n₀ C' τ a x T U d ξ u w t h g hg arr ref hV hq hN hw s hs l hl hL p ht hx
  let c := w.Φ (s,l)
  let Q := RegularCost.lowered T (ε^50/2)
  have hf := hG h g hg hV hCoeff.flat hq (by omega) hw
    (fun s hs l hl y => (at_label h g hg hRead hrS hCoeff hs hl y).1) s hs l hl hL
  have hsmall' : ε^q/2+L₀*ε ≤ B := by
    have hp : ε^q ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one he.1.le he.2.le (show 1 ≤ q by omega)
    linarith only [hp,hsmall]
  obtain ⟨hPos,hSlope,hDom,hOld⟩ := CollarRoof.actual_roof_data arr ref he.1 (by omega) hsmall'
  have hs₀ : 0 < s :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset hs)).1.1.le)
  have hslab (X : ℝ) (hX : |X-c| ≤ r₁) : s < Q X := by
    have hband := centered_plane_slab h g hg hd hw (interior_subset hs) hl hL
    have hXX : X ∈ Icc (c-lo i*δ^3/64) (c+lo i*δ^3/64) := by
      have hsides := abs_le.mp hX
      have hrL : r₁ ≤ lo i*δ^3/64 := by linarith only [hr₁,hrWide]
      exact ⟨by linarith only [hsides.1,hrL],by linarith only [hsides.2,hrL]⟩
    have hin := actual_slab_in_old_roof h g hd hw (interior_subset hs) (hband X hXX) (fun _ => 0)
    have hR : time 2 (event s X (fun _ => 0)) <
        Q (Cartesian.longitudinal 2 (event s X (fun _ => 0))) := hin.2
    simpa only [FullAtlas.time_event,FullAtlas.long_event] using hR
  have hgerm (z : Strip.Point 2) (hz : |z 0| ≤ 2*r₁) := hf z (hz.trans hrWide)
  have hphys (z : Strip.Point 2) (hz : |z 0| ≤ 2*r₁) :
      ‖P (normalizedSlice s c ε u.sol z)‖ ≤ ‖P‖*K :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hgerm z hz).2.1 [] (by simp)) (norm_nonneg _))
  exact hSolve ⟨he₀.1,he₀.2.le⟩ hPos hSlope hs₀ htent.1 hslab u arr.greatest hDom
    hηB hBall hOld (hSpeed ε ξ) (fun z hz => (hgerm z hz).1)
    (fun z hz => (hgerm z hz).2.1) (fun z hz => (hgerm z hz).2.2 0)
    (fun z hz => (hgerm z hz).2.2 1) hphys p (htent.2 s c p ht hx)

set_option maxHeartbeats 1500000 in
theorem cauchy_collar_jets {i : Family} {ρ L V D₀ κ H : ℝ}
    (hrS : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P n₀ : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t →
      PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ n₀ T U τ x →
      (∃ Z, Regional.Control ε Z V) →
      260 ≤ q → m+9 ≤ N → δ ≤ ρ/4 →
      ∀ s ∈ interior (Times ε τ i), ∀ l, δ/2 ≤ |l| → |l| ≤ δ →
      ∀ p : Cartesian.Space 2,
        time 2 p-s ∈ Ioc 0 (2*ε^50) →
        |Cartesian.longitudinal 2 p-w.Φ (s,l)| ≤ D₀*(ε^26+ε^49) →
        p ∈ u.dom ∧ (∀ α : PressureWord.Word, α.length ≤ m →
          ‖PressureWord.jet α (scaledField ε u.sol) p‖ ≤ C) := by
  obtain ⟨a,ha,C,hC,hWide⟩ :=
    cauchy_collar_fixed_width (ρ := ρ) (L := L) (V := V) hrS δ hd m
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, D₀*(ε^26+ε^49) ≤ a := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hc : ContinuousAt (fun e : ℝ => D₀*(e^26+e^49)) 0 :=
      continuousAt_const.mul ((continuousAt_id.pow 26).add (continuousAt_id.pow 49))
    exact (hc.eventually_lt continuousAt_const (by simpa using ha)).mono fun _ h => h.le
  refine ⟨C,hC,fun L₀ => ?_⟩
  filter_upwards [hWide L₀,he] with ε h hdist
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ C' τ a x T U d ξ u w t
    he hstrip hg arr ref hV hq hN hw s hs l hl hL p ht hx
  obtain ⟨hin,_,hjets⟩ := h he hstrip hg arr ref hV hq hN hw s hs l hl hL p ht (hx.trans hdist)
  exact ⟨hin,hjets⟩


end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.cauchy_collar_jets

#print axioms MHDFourCusp.Terminal.EntranceCell.cauchy_collar_fixed_width
