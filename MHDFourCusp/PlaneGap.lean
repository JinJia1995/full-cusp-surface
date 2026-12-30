import MHDFourCusp.PressureTaylor

/-!
# The pressure gap on a fixed rectangle, hq:planegap

All four families use the same radius, selected before ε. The
estimates extend to the terminal slice. The time derivative there is
taken from the incoming side. A sharper expansion holds on the entire
reference chart, even before the radius is reduced.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R ρ l t b d s y x₀ B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}

variable {L : ℝ}

/-- The pressure derivatives here are actual derivatives. The exact
formulas giving their continuous traces are in PressureDifferential. -/
structure PlaneGap (ε η R ρ L : ℝ) (U : Field) (τ a x : Family → ℝ) (i : Family)
    (w : Reference ε η R U τ a x i) : Prop extends Accurate ε η R L U τ a x i w where
  size : ρ ∈ Ioo (0:ℝ) (R/4)
  compression : ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i), ∀ y, |y| ≤ ρ →
    HasDerivWithinAt (fun u => w.J (u,y)) (w.Jt (s,y)) (Iic s) s ∧
    ε*i.k/2 ≤ -w.Jt (s,y) ∧ -w.Jt (s,y) ≤ 3*ε*i.k/2
  curvature : ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i), ∀ y, |y| ≤ ρ →
    3*(timingData i).curvature/4 ≤ deriv (deriv (fiber w.J s)) y ∧
    deriv (deriv (fiber w.J s)) y ≤ 5*(timingData i).curvature/4
  face : ∀ y, |y| ≤ ρ →
    (timingData i).curvature/4*y^2 ≤ w.J (τ i,y) ∧
    w.J (τ i,y) ≤ 3*(timingData i).curvature/4*y^2
  shape : ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i), ∀ y, |y| ≤ ρ →
    ε*i.k/2*(τ i-s) + (timingData i).curvature/4*y^2 ≤ w.J (s,y) ∧
    w.J (s,y) ≤ 3*ε*i.k/2*(τ i-s) + 3*(timingData i).curvature/4*y^2

namespace PlaneGap
variable {w : Reference ε η R U τ a x i}

theorem time_derivative (h : PlaneGap ε η R ρ L U τ a x i w)
    (hs : s ∈ Ioo ((timingData i).time ε-η) (τ i)) (hy : |y| ≤ ρ) :
    ε*i.k/2 ≤ -deriv (fun u => w.J (u,y)) s ∧
    -deriv (fun u => w.J (u,y)) s ≤ 3*ε*i.k/2 ∧
    |deriv (fun u => w.J (u,y)) s + ε*i.k| ≤ L*ε^2 := by
  have hq : (s,y) ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R :=
    ⟨Ioo_subset_Ioc_self hs,abs_lt.mp (hy.trans_lt h.size.2)⟩
  have hd : HasDerivAt (fun u => w.J (u,y)) (w.Jt (s,y)) s :=
    (w.J_time hq).hasDerivAt (Ioc_mem_nhds hs.1 hs.2)
  rw [hd.deriv]
  have he := (h.compression s (Ioo_subset_Ioc_self hs) y hy).2
  exact ⟨he.1,he.2,(h.all _ hq).time⟩

theorem time_face (h : PlaneGap ε η R ρ L U τ a x i w) (hy : |y| ≤ ρ) :
    ε*i.k/2 ≤ -derivWithin (fun u => w.J (u,y)) (Iic (τ i)) (τ i) ∧
    -derivWithin (fun u => w.J (u,y)) (Iic (τ i)) (τ i) ≤ 3*ε*i.k/2 := by
  obtain ⟨hd,hb⟩ := h.compression _ (right_mem_Ioc.mpr w.ch.start) _ hy
  rw [hd.derivWithin (uniqueDiffOn_Iic _ _ (mem_Iic.mpr le_rfl))]
  exact hb

theorem of_accuracy (h : Accurate ε η R L U τ a x i w) (hρ : ρ ∈ Ioo (0:ℝ) (R/4))
    (ht : τ i ≤ (timingData i).time ε + η)
    (hk : L*ε ≤ i.k/2) (hc : L*(ρ+ε*(2*η)+ε) ≤ (timingData i).curvature/4) :
    PlaneGap ε η R ρ L U τ a x i w := by
  have inside (s y : ℝ) (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hy : |y| ≤ ρ) :
      (s,y) ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R :=
    ⟨hs,abs_lt.mp (hy.trans_lt hρ.2)⟩
  have small (s y : ℝ) (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hy : |y| ≤ ρ) :
      L*(GapEstimate.distance ε (τ i) (s,y) + ε) ≤ (timingData i).curvature/4 := by
    have hu : τ i-s ≤ 2*η := by linarith only [ht,hs.1]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (add_le_add hy (mul_le_mul_of_nonneg_left hu h.pos.le)) ε) h.cost.le) hc
  have vert : L * ε^2 ≤ ε*i.k/2 := by linarith only [mul_le_mul_of_nonneg_right hk h.pos.le]
  have face (y : ℝ) (hy : |y| ≤ ρ) :
      (timingData i).curvature/4*y^2 ≤ w.J (τ i,y) ∧
      w.J (τ i,y) ≤ 3*(timingData i).curvature/4*y^2 := by
    have hb := small (τ i) y (right_mem_Ioc.mpr w.ch.start) hy
    simp only [GapEstimate.distance,sub_self,mul_zero,add_zero] at hb
    have h₀ := (h.terminal (hy.trans_lt hρ.2)).2.trans
      (mul_le_mul_of_nonneg_right hb (sq_nonneg y))
    constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2]
  refine ⟨h,hρ,?_,?_,face,?_⟩
  · intro s hs y hy
    have hq := inside _ _ hs hy
    have hd : HasDerivWithinAt (fun u => w.J (u,y)) (w.Jt (s,y)) (Iic s) s :=
      (w.J_time hq).mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsLE hs.1)
        (Ioc_subset_Ioc_right hs.2))
    have hv := abs_le.mp ((h.all _ hq).time.trans vert)
    exact ⟨hd,by linarith only [hv.2],by linarith only [hv.1]⟩
  · intro s hs y hy
    have hq := inside _ _ hs hy
    have hd : deriv (deriv (fiber w.J s)) y = w.Jαα (s,y) := (w.J_label_twice hq).deriv
    rw [hd]
    have hv := abs_le.mp ((h.all _ hq).second.trans (small _ _ hs hy))
    exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  · intro s hs y hy
    have hv := abs_le.mp ((h.in_time hs (hy.trans_lt hρ.2)).trans
      (mul_le_mul_of_nonneg_right vert (sub_nonneg.mpr hs.2)))
    obtain ⟨ha,hb⟩ := face y hy
    exact ⟨by linarith only [ha,hv.1],by linarith only [hb,hv.2]⟩

end PlaneGap

theorem uniform_gap (η : ℝ) (C : Family → ℝ) (hR : 0 < R) :
    ∃ ρ L : ℝ, ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < L ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D r T U τ a x}, Ready ε η D r C T U τ a x →
        ∀ i (w : Reference ε η R U τ a x i), PlaneGap ε η R ρ L U τ a x i w := by
  obtain ⟨L,hL,hl⟩ := uniform_accuracy C
  have small : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ i, L*ρ < (timingData i).curvature/4 := by
    refine eventually_all.mpr fun i => ?_
    apply (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
    simpa using div_pos (timingData i).curvature_pos (show (0:ℝ) < 4 by norm_num)
  obtain ⟨ρ,hρ,hr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (div_pos hR (show (0:ℝ) < 4 by norm_num)))).and
    (eventually_nhdsWithin_of_eventually_nhds small)).exists
  have hs : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i : Family,
      L*ε < i.k/2 ∧ L*(ρ+ε*(2*η)+ε) < (timingData i).curvature/4 := by
    refine eventually_all.mpr fun i => Filter.Eventually.and ?_ ?_
    · apply (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      simpa using half_pos i.k_pos
    · apply (show Continuous (fun ε : ℝ => L*(ρ+ε*(2*η)+ε)) by fun_prop).continuousAt.eventually_lt
        continuousAt_const
      simpa using hr i
  refine ⟨ρ,L,hρ,hL,?_⟩
  filter_upwards [hl,eventually_nhdsWithin_of_eventually_nhds hs,self_mem_nhdsWithin]
    with ε he hk hε D r T U τ a x h i w
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (h.formation.hit i).trace
  exact PlaneGap.of_accuracy ⟨hL,hε,he h i w⟩ hρ hit.early.le (hk i).1.le (hk i).2.le

/-- Four physical reference charts on a single development, with
uniform derivative bounds, leading coefficients and error estimates. -/
theorem plane_gap :
    ∃ (D r R ρ L : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ R ∈ Ioo (0:ℝ) (1/2) ∧
      ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < L ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i,
          Realized ε 1 D r R C T U τ a x d i w ∧ PlaneGap ε 1 R ρ L U τ a x i w := by
  obtain ⟨D,r,R,C,hD,hr,hr',hR,hC,h⟩ := plane_reference
  obtain ⟨ρ,L,hρ,hL,hu⟩ := uniform_gap 1 C hR.1
  refine ⟨D,r,R,ρ,L,C,hD,hr,hr',hR,hρ,hL,hC,?_⟩
  filter_upwards [h,hu] with ε he hg
  obtain ⟨T,U,τ,a,x,d,hd,hw⟩ := he
  refine ⟨T,U,τ,a,x,d,hd,fun i => ?_⟩
  obtain ⟨w,hw⟩ := hw i
  exact ⟨w,hw,hg hw.ready i w⟩

end MHDFourCusp.Terminal
end
