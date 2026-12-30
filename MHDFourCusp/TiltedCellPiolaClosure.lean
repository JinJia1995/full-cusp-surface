import MHDFourCusp.TiltedCellPiola
import MHDFourCusp.TiltedPhysicalJetBudget

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter MeasureTheory
open PressureRows (Chart D Axis db dy)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity)
open Divergence (dt)
open scoped ContDiff Topology

/-- On an actual smooth positive cut family under the provisional
energy envelope, initial O(ε) raw first jets stay O(ε). The physical
Piola term then has a word-independent coefficient of size ε/m in
exactly the tilted current. This does not assert the energy envelope. -/
theorem piola_defect_on_actual_prefix (b : Box) (hw : b.lo 0 < b.hi 0)
    (K : Set State) (hk : IsCompact K) (hΩ : K ⊆ Ω)
    (G₀ G G₁ M η H C₀ Emax : ℝ)
    (hG₀ : 0 ≤ G₀) (hG : 0 ≤ G) (hG₁ : 0 ≤ G₁) (hM : 0 ≤ M)
    (hη : 0 < η) (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) :
    ∃ L ≥ (0 : ℝ),
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (ε E₀ α κ : ℝ) (N : ℕ) (m : ℝ → ℝ),
      0 ≤ ε → 0 ≤ E₀ → E₀ ≤ Emax → α < 2 → 16 ≤ N →
      Time.Clock m b.start b.stop κ →
      m b.start / (κ*(1-α/2)) ≤ ε →
      t dt = 1 → t db = 0 → (∀ i : Axis, t (dy i) = 0) →
      let F := affineClock t d₀ g
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
        m s ≤ q.J (F (event s z)) ∧ q.J (F (event s z)) ≤ 1) →
      (∀ s ∈ Icc b.start b.stop, ∃ U : Set Point, IsOpen U ∧
        (∀ z : Cell b, event s z ∈ U) ∧
        ContDiffOn ℝ ∞ (state q ∘ F) U ∧ ContDiffOn ℝ ∞ (q.Φ ∘ F) U) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity q F ε N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E₀*(m b.start / m s)^α) →
      (∀ z : Cell b, ∀ j : Index, ‖jet [j] (q.U ∘ F) (event b.start z)‖ ≤ C₀*ε) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
        let x := event s z
        let p := F x
        let a := fun i : Axis => t x * D (dy i) g x
        PressureWord.Smooth q p → q.U p ∈ K →
        DifferentiableAt ℝ g x → D dt g x = 0 → D db g x = 0 →
        0 < g x → g x ≤ G₀ → |(g x)⁻¹| ≤ G →
        (∀ i : Axis, |rawClockSlope t g x i| ≤ G₁) →
        (∀ i : Axis, |q.U p (v i.succ)| + ConeSpeed.speed (q.U p) ≤ 7/4) →
        (∀ w, ‖w‖^2 ≤ M * A q p w w) →
        η ≤ 1-(7/4 : ℝ)*∑ i, |a i| →
        1 + |D dt q.Φ p| + ∑ i : Axis, |q.K i p| ≤ H →
        ∀ β : Word,
          let W := entranceWordColumn q t d₀ g β
          let B := Corrected.B (c q p) (W p)
          let Z := (base q).Z W p
          let curve := (base q).curve W p
          let metric := (base q).S p
          |g x * (ColumnFlux.defect curve metric Z + ∑ i, ColumnFlux.defect curve metric (B i))| ≤
            (L*ε/m s) * affineColumnCurrent q W t d₀ g .t x := by
  obtain ⟨L₀,hL₀,hpi⟩ := entrance_word_piola_current_bound K hk hΩ
  obtain ⟨C,hC,hjet⟩ := raw_first_jets_paid_by_cut_energy b hw
  let P := C₀ + C*Real.sqrt Emax
  let R := (G+2*(1+G₁)+H)*P
  let L := G₀*L₀*R*M/η
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨L,div_nonneg (by positivity) hη.le,?_⟩
  intro q t d₀ g ε E₀ α κ N m hε hE₀ hEmax' hα hN hclock hshort ht hb hy F hJ hS hE hentry
  intro s hs z x p a h hu hg h0 hgb hgpos hg₀ hginv hgsl hspeed hnorm hmargin hgeom β W B Z curve metric
  let hm := hclock.pos s hs
  have happ (j : Index) : ‖jet [j] (q.U ∘ F) x‖ ≤ P*ε := by
    have h := hjet q F ε E₀ α κ (C₀*ε) N m hE₀ hα hN hclock
      (fun r hr y => (hclock.pos r hr).le.trans (hJ r hr y).1) hS hE hentry s hs z j
    have e : C*Real.sqrt E₀ * m b.start / (κ*(1-α/2)) ≤ C*Real.sqrt Emax*ε := by
      rw [mul_div_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEmax') hC)
        hshort (div_nonneg (hclock.pos _ (left_mem_Icc.mpr b.time)).le
          (mul_nonneg hclock.rate.le (by linarith only [hα]))) (by positivity)
    exact h.trans ((add_le_add_left e _).trans_eq (by dsimp [P]; ring))
  obtain ⟨ht',hb',hy'⟩ := native_first_jets_from_pulled q t d₀ g x ht hb hy hg h0 hgb
    hgpos.ne' h (P*ε) G G₁ hginv hgsl (happ (index .t)) (happ (index .a))
    (fun i => happ (index (.y i)))
  have hj := hJ s hs z
  have hv := piola_first_jet_scale q p ε H P G G₁ hε hP hG hG₁
    (hm.le.trans hj.1) hj.2 hgeom ht' hb' hy'
  let q₀ := 1-(7/4 : ℝ)*∑ i, |a i|
  have hq₀ : 0 < q₀ := hη.trans_le hmargin
  have hv0 : 0 ≤ q.J p * (‖D dt q.U p‖ + ∑ i : Axis, ‖D (dy i) q.U p‖) +
        (1 + |D dt q.Φ p| + ∑ i : Axis, |q.K i p|) * ‖D db q.U p‖ := by
    have hj0 := h.valid.positive
    positivity
  refine (hpi q t d₀ g x β M (m s) h hu hspeed hnorm hgpos.le hM hm hj.1 hq₀).trans ?_
  have hf := affineColumnCurrent_time_nonneg q W t d₀ g x h.valid hspeed (by change (7/4 : ℝ)*∑ i, |a i| ≤ 1; dsimp only [q₀] at hq₀; linarith only [hq₀])
  apply mul_le_mul_of_nonneg_right _ hf
  apply div_le_div_of_nonneg_right _ hm.le
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hg₀ hL₀) hv hv0 (mul_nonneg hG₀ hL₀)) hM
  refine (div_le_div_of_nonneg_right hp hq₀.le).trans ?_
  calc
    _ ≤ G₀*L₀*(R*ε)*M/η := div_le_div_of_nonneg_left (by positivity) hη hmargin
    _ = L*ε := by dsimp only [L]; ring

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.piola_defect_on_actual_prefix
