import MHDFourCusp.TiltedMovingGradient
import MHDFourCusp.GeneralPencilBounds

/-!
# Both sides of the physical gradient estimate for a bounded pressure row
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db D)
open PressureRows (Eigen)
open scoped ContDiff

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q q₀ : Chart} {t₀ ε T B k r c C : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}

private theorem Trial.initial_normal_value (d : Trial u q₀ t₀ i ε g w)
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

private theorem scaled_pressure_bounds {z : Point} {H : ℝ} {e₀ : Eigen}
    (he : 0 < ε) (hH : 0 < H)
    (row : q.e = e₀.scaled ε) (hrow : ‖e₀.ℓ‖ ≤ H)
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
        rw [row]
        exact mul_le_mul_of_nonneg_right ((rate_row e₀ he).trans (div_le_div_of_nonneg_right hrow he.le)) (norm_nonneg _)
  rw [← one_div,div_le_iff₀ hH]
  exact estimate.trans_eq (by ring)

/-- The two-sided estimate in physical coordinates on each chart fibre.
The dimensionless derivative is the norm of the actual Cartesian
longitudinal derivative divided by the amplitude. -/
theorem Budget.gradient_at (w : Budget) (i : Family) (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B)
    {H₀ : ℝ} (hH₀ : 0 < H₀) :
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : Eigen}, ‖e₀.ℓ‖ ≤ H₀ → ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      {r c C : ℝ},
      a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k C a b →
      q₀.e = e₀.scaled ε →
      (∀ y : Icc a b, ‖D db q₀.U (atLabel t₀ y)‖ ≤ B*ε) →
      ∀ (y : Icc a b) s, s ∈ Ico 0 d.T →
        let J := normalSpacing d.q d.F y s
        let X := normalPosition d.q d.F y s
        Tube.Slice J r (tubeLow i k) (tubeHigh i w) (ε*(d.T-s)) (y.val 0) →
        ∀ m, Tube.Minimizes J r m →
        ∀ x ∈ Tube.Labels r, let p := physicalRay d.q d.F (normalLabel y x) s
          let scale := ε*(d.T-s)+|X x-X m|^((2:ℝ)/3)
          p ∈ u.dom ∧ l*ε ≤ scale * ‖D db u.sol p‖ ∧ scale * ‖D db u.sol p‖ ≤ H*ε := by
  obtain ⟨l,H,hl,hH,grad⟩ := Tube.physical_scale (tubeLow_pos i hk) (tubeHigh_pos i w)
    (inv_pos.mpr hH₀) (show 0 < B+2 by positivity)
  refine ⟨l,H,hl,hH,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.normal_state_drift i] with ε he drift e₀ row₀
  intro P u q₀ t₀ a b g d r c C left right src row initial y s hs J X slice m hm x hx p scale
  have member (t : ℝ) (ht : t ∈ Tube.Labels r) : t ∈ Icc (a 0) (b 0) := by
    rw [left,right]
    exact ht
  let z : Icc a b := ⟨_,normalLabel_mem y (member x hx)⟩
  have hd := d.data s hs z
  have size : ‖D db d.q.U (d.F (atLabel s z))‖ ≤ (B+2)*ε := by
    have dif := drift d s hs z
    rw [d.initial_normal_value (y := z) src] at dif
    have small : ε^5 ≤ ε := pow_le_of_le_one he.1.le he.2.le (by decide)
    linarith only [(norm_sub_norm_le _ _).trans dif,initial z,small]
  have bounds := scaled_pressure_bounds he.1 hH₀ (d.row.trans row) row₀ hd.1 size
  have col : D db d.q.u (d.q.graph (d.F (atLabel s z))) = D db u.sol p :=
    DFunLike.congr_fun (hd.2.2.2.2.2.fderiv_eq (𝕜 := ℝ)) db
  rw [col] at bounds
  have measure := grad slice (mul_pos he.1 (sub_pos.mpr hs.2)) hm
    (fun t ht => d.normalPosition_deriv y hs (member t ht)) hx
    (‖D db u.sol p‖/ε) (div_nonneg (norm_nonneg _) he.1.le) bounds.1 bounds.2
  rw [← mul_div_assoc] at measure
  exact ⟨hd.2.2.2.2.1,(le_div_iff₀ he.1).mp measure.1,(div_le_iff₀ he.1).mp measure.2⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.gradient_at
