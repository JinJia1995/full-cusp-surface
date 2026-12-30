import MHDFourCusp.TiltedMovingPole
import MHDFourCusp.TiltedCollarSpectrum
import MHDFourCusp.HighCauchy
import MHDFourCusp.TiltedChartMeasured

/-!
# Cartesian gradient in the tube of a minimizing label

The pressure gradient is estimated in the physical units of the
fixed MHD eigenline. Its lower bound uses the signed pressure row,
and its upper bound comes from the entrance and the drift of the
normal letter. No uniform bound for a physical inverse spacing
is invoked.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db D)
open Collar (fixedEigen fixed_row_norm)
open scoped ContDiff

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q q₀ : Chart} {t₀ ε T B k r c C : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}

/-- The first normal derivative costs one power of ε on every slice
provided it has that size on the entrance. The estimate here is for
the unnormalized, physical state. -/
theorem Budget.normal_state_drift (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
      ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b,
        ‖D db d.q.U (d.F (atLabel s y)) - D db d.q.U (atLabel t₀ y)‖ ≤ 2*ε^5 := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, (w.B₀+1)*(51/49)*ε^45 < 1 :=
    (show ContinuousAt (fun x : ℝ => (w.B₀+1)*(51/49)*x^45) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,
    packed_last (X := State) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      w.E w.Δ w.area w.B₀ w.J₀ w.hΔ w.ha w.hB i] with ε he small pack
  intro P u q₀ t₀ a b g d s hs y
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  obtain ⟨_,⟨_,last⟩,trace⟩ := pack a b d.sub d.sides width d.area 0 d.T d.N
    (state d.q ∘ d.F) (fun β => jet β (d.q.Φ ∘ d.F)) d.S d.pos d.order d.low
    (fun s hs y => ⟨(d.data s hs y).1.valid.positive,(d.data s hs y).2.2.2.1⟩)
    (fun y => ⟨d.cap y,d.rate y⟩) d.jets d.paid d.upper
    (fun short => d.restart (by simpa only [zero_add] using short))
  obtain ⟨W,_,_,dev,entry⟩ := trace [some 0] (by simp)
  let f := fun s => jet [some 0] (state d.q ∘ d.F) (atLabel s y)
  have letter (t) (ht : t ∈ Ico 0 d.T) : (f t).1 = D db d.q.U (d.F (atLabel t y)) :=
    state_deriv (d.data t ht y).1 (d.data t ht y).2.2.1 (d.data t ht y).2.2.2.1.self_of_nhds
  have orig := letter 0 ⟨le_rfl,d.pos⟩
  rw [d.clock,zero_mul,add_zero] at orig
  rw [← orig,← letter s hs]
  refine (norm_fst_le (f s - f 0)).trans ((norm_sub_le_norm_sub_add_norm_sub _ (W y) _).trans ?_)
  rw [norm_sub_rev (f s)]
  have dt : d.T - s ≤ (51/49)*ε^50 := (sub_le_sub_left hs.1 _).trans last.duration
  have cap := mul_le_mul_of_nonneg_left dt (add_nonneg w.hB zero_le_one)
  refine (add_le_add ((dev s hs y).trans cap) (entry y)).trans ?_
  linarith only [mul_lt_mul_of_pos_right small (pow_pos he.1 5)]

private theorem Trial.normal_state_initial (d : Trial u q₀ t₀ i ε g w)
    {y : Icc a b} (src : Source u q₀ t₀ ε c k C a b) :
    D db d.q.U (atLabel t₀ y) = D db q₀.U (atLabel t₀ y) := by
  have hd := d.data 0 ⟨le_rfl,d.pos⟩ y
  simp only [d.clock,zero_mul,add_zero] at hd
  have meet : d.q.graph (atLabel t₀ y) = q₀.graph (atLabel t₀ y) := by
    simp only [Chart.graph,d.initial y]
  have agree : d.q.u =ᶠ[𝓝 (d.q.graph (atLabel t₀ y))] q₀.u :=
    hd.2.2.2.2.2.trans (by rw [meet]; exact (src.field y).symm)
  rw [← (cartesian_gradient hd.1).1,← (cartesian_gradient (src.smooth y)).1,
    (d.source_germ y (src.smooth y) (src.field y)).eq_of_nhds]
  unfold D
  rw [agree.fderiv_eq (𝕜 := ℝ),meet]

private theorem scaled_state_bounds {z : Point} {H : ℝ}
    (he : 0 < ε) (hH : 0 < H)
    (row : q.e = (fixedEigen i).scaled ε) (hrow : ‖(fixedEigen i).ℓ‖ ≤ H)
    (sm : Smooth q z) (top : ‖D db q.U z‖ ≤ B*ε) :
    H⁻¹ ≤ q.J z*(‖D db q.u (q.graph z)‖/ε) ∧
      q.J z*(‖D db q.u (q.graph z)‖/ε) ≤ B := by
  have eq : q.J z * (‖D db q.u (q.graph z)‖/ε) = ‖D db q.U z‖/ε := by
    rw [← (cartesian_gradient sm).1,norm_smul,Real.norm_eq_abs,abs_of_pos sm.valid.positive,mul_div_assoc]
  rw [eq]
  refine ⟨?_,(div_le_iff₀ he).mpr top⟩
  have gauge : q.e.ℓ (D db q.U z) = 1 :=
    ((sm.valid.gauge db).self_of_nhds).trans PressureRows.label_b
  have estimate : 1 ≤ H/ε * ‖D db q.U z‖ := by
    calc
      (1:ℝ) = ‖q.e.ℓ (D db q.U z)‖ := by rw [gauge,norm_one]
      _ ≤ ‖q.e.ℓ‖ * ‖D db q.U z‖ := q.e.ℓ.le_opNorm _
      _ ≤ _ := by
        rw [row,fixed_row_norm i he]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrow he.le) (norm_nonneg _)
  rw [← one_div,div_le_iff₀ hH]
  exact estimate.trans_eq (by ring)

/-- The two-sided estimate in physical coordinates on each chart fibre.
The dimensionless derivative is the norm of the actual Cartesian
longitudinal derivative divided by the amplitude. -/
theorem Budget.gradient (w : Budget) (i : Family) (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      {r c C : ℝ},
      a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k C a b →
      q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, ‖D db q₀.U (atLabel t₀ y)‖ ≤ B*ε) →
      ∀ (y : Icc a b) s, s ∈ Ico 0 d.T →
        let J := normalSpacing d.q d.F y s
        let X := normalPosition d.q d.F y s
        Tube.Slice J r (tubeLow i k) (tubeHigh i w) (ε*(d.T-s)) (y.val 0) →
        ∀ m, Tube.Minimizes J r m →
        ∀ x ∈ Tube.Labels r, let p := physicalRay d.q d.F (normalLabel y x) s
          let scale := ε*(d.T-s)+|X x-X m|^((2:ℝ)/3)
          p ∈ u.dom ∧ l*ε ≤ scale * ‖D db u.sol p‖ ∧ scale * ‖D db u.sol p‖ ≤ H*ε := by
  obtain ⟨_,L,spec⟩ := Collar.common_spectrum
  obtain ⟨l,H,hl,hH,grad⟩ := Tube.physical_scale (tubeLow_pos i hk) (tubeHigh_pos i w)
    (inv_pos.mpr spec.cost) (show 0 < B+2 by positivity)
  refine ⟨l,H,hl,hH,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.normal_state_drift i] with ε he drift
  intro P u q₀ t₀ a b g d r c C left right src row initial y s hs J X slice m hm x hx p scale
  have member (t : ℝ) (ht : t ∈ Tube.Labels r) : t ∈ Icc (a 0) (b 0) := by
    rw [left,right]
    exact ht
  let z : Icc a b := ⟨_,normalLabel_mem y (member x hx)⟩
  have hd := d.data s hs z
  have size : ‖D db d.q.U (d.F (atLabel s z))‖ ≤ (B+2)*ε := by
    have dif := drift d s hs z
    rw [d.normal_state_initial (y := z) src] at dif
    have small : ε^5 ≤ ε := pow_le_of_le_one he.1.le he.2.le (by decide)
    linarith only [(norm_sub_norm_le _ _).trans dif,initial z,small]
  have bounds := scaled_state_bounds he.1 spec.cost (d.row.trans row) (spec.row i) hd.1 size
  have col : D db d.q.u (d.q.graph (d.F (atLabel s z))) = D db u.sol p :=
    DFunLike.congr_fun (hd.2.2.2.2.2.fderiv_eq (𝕜 := ℝ)) db
  rw [col] at bounds
  have measure := grad slice (mul_pos he.1 (sub_pos.mpr hs.2)) hm
    (fun t ht => d.normalPosition_deriv y hs (member t ht)) hx
    (‖D db u.sol p‖/ε) (div_nonneg (norm_nonneg _) he.1.le) bounds.1 bounds.2
  rw [← mul_div_assoc] at measure
  exact ⟨hd.2.2.2.2.1,(le_div_iff₀ he.1).mp measure.1,(div_le_iff₀ he.1).mp measure.2⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber

namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem)
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (Source Budget atLabel normalLabel normalSpacing
  normalPosition physicalRay tubeLow tubeHigh)
open MHD.PressureRows (D db Chart)
open Collar (fixedEigen)

/-- This estimate concerns the measured Cauchy entrance, not a separate
pressure model. The constant is fixed before ε and before the data. -/
theorem initial_pressure_column (i : Family) (ρ L M : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R δ κ K H V G Y Z J Λ A W X : ℝ} {n q n₀ : ℕ}
        {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i},
        HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w → 54 ≤ q →
        ∀ y : Icc B.lo B.hi, ‖D db (chart u w ρ).U (atLabel B.start y)‖ ≤ C*ε := by
  obtain ⟨r,H,spec⟩ := Collar.common_spectrum
  have cont : ContinuousOn (fixedEigen i).vector (Collar.spectralBall r) :=
    fun v hv => (spec.spec i v hv).2.2.continuousAt.continuousWithinAt
  obtain ⟨D₀,coeff⟩ := (Collar.spectralBall_compact r).exists_bound_of_continuousOn cont
  let C₀ := max 0 (L + residualCost i ρ M)
  have cost : 0 ≤ C₀ := le_max_left _ _
  have small : ∀ᶠ ε : ℝ in 𝓝 0, firstCost i L ρ M * ε < r :=
    (show ContinuousAt (fun ε => firstCost i L ρ M * ε) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using spec.pos)
  refine ⟨max 0 D₀ + C₀,add_nonneg (le_max_left _ _) cost,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε he fee
  intro R δ κ K H' V G Y Z J Λ A W X n q n₀ B τ a x U ξ u w cell hq y
  let f := chart u w ρ
  let z := atLabel B.start y
  have start := left_mem_Icc.mpr B.time
  have pt := cell.points B.start start y y.property
  have cap : f.J z ≤ 1 := cell.clock.upper _ start y y.property
  have mem : f.args z ∈ Collar.spectralBall r :=
    spec.contains (Metric.mem_closedBall.mpr (pt.first.trans fee.le))
  have normal : ‖f.e.vector (f.args z)‖ ≤ max 0 D₀ * ε := by
    change ‖ε • (fixedEigen i).vector (f.args z)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1,mul_comm]
    exact mul_le_mul_of_nonneg_right ((coeff _ mem).trans (le_max_right _ _)) he.1.le
  have hv : ‖f.V z‖ ≤ C₀ * ε := by
    refine (norm_fst_le (state f z).2.2).trans ((pt.residual hq).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg he.1.le 3)).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.1.le he.2.le (by decide)) cost)
  have pos : 0 < f.J z := pt.smooth.valid.positive
  have eq : D db f.U z = f.e.vector (f.args z) + f.J z • f.V z := (Chart.F_eq pos.ne').symm
  change ‖D db f.U z‖ ≤ _
  rw [eq,add_mul]
  refine (norm_add_le _ _).trans (add_le_add normal ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  exact (mul_le_of_le_one_left (norm_nonneg _) cap).trans hv


end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.normal_state_drift
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.gradient
#print axioms MHDFourCusp.Terminal.EntranceCell.initial_pressure_column
