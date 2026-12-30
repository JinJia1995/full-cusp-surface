import MHDFourCusp.PressureJets

/-!
# A pressure interval fixed before the Cauchy amplitude

Use the row from the initial profile. At contact the initial-label
derivative of the pressure divided by ε tends to the initial slope.
On a fixed label interval it varies by at most a constant times
the radius. In time it varies by only O(ε²). The latter estimate also
controls the displacement of the central pressure label.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure PlaneRays Regional Set Filter Topology
open scoped ContDiff

variable {i : Family} {U : Field} {l t b s y d : ℝ} {q : Point}
  {ε η D r B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ} {K : Set State}

namespace Chart

def pressure (ch : Chart i U l t b) (d : ℝ) : Scalar :=
  fun q => (ch.state q p - ch.state (t,b) p) / d

theorem row_eq (ch : Chart i U l t b) (d : ℝ) (q : Point) :
    row d (ch.state q - ch.state (t,b)) = ch.pressure d q := by
  rw [pressure,div_eq_inv_mul]
  rfl

@[simp] theorem central (ch : Chart i U l t b) (d : ℝ) :
    ch.pressure d (t,b) = 0 := by simp [pressure]

theorem smooth (ch : Chart i U l t b) (d : ℝ) :
    ContDiffOn ℝ ∞ (ch.pressure d) (closed l t b) :=
  (((coord p).contDiff.comp_contDiffOn ch.value.smooth).sub contDiffOn_const).div_const _

end Chart

namespace PressureJets
variable (P : PressureJets i U l t b)

/-- This definition also supplies the derivative at the terminal face. -/
def μ (d : ℝ) : Scalar := fun q => P.F 1 0 q / d

theorem mu_smooth (d : ℝ) : ContDiffOn ℝ ∞ (P.μ d) (closed l t b) :=
  (P.trace.smooth 1 0).div_const _

theorem mu_eq (ch : Chart i U l t b) (d : ℝ) (hq : q ∈ closed l t b) :
    deriv (fiber (ch.pressure d) q.1) q.2 = P.μ d q :=
  (((P.derivative ch hq).sub_const (ch.state (t,b) p)).div_const d).deriv

theorem mu_row (ch : Chart i U l t b) (d : ℝ) (hq : q ∈ closed l t b) :
    row d (ch.dz q (0,1)) = P.μ d q := by
  have he := (P.derivative ch hq).unique ((coord p).hasFDerivAt.comp_hasDerivAt q.2 (ch.label hq))
  rw [μ,he,div_eq_inv_mul]
  rfl

end PressureJets

private theorem close_slope (i : Family) (B C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u : State, ‖u-rest‖ ≤ B*ε →
      ∀ v : ℝ, |v-ε*Pressure.slope i| ≤ C*ε^2 →
        |v*(gamma*u p)/(ε*Pressure.slope i)-1| < δ := by
  let f : State × ℝ → ℝ := fun z => z.2*(gamma*z.1 p)/Pressure.slope i
  have hf : Continuous f :=
    (continuous_snd.mul (continuous_const.mul ((coord p).continuous.comp continuous_fst))).div_const _
  have h₀ : f (rest,Pressure.slope i) = 1 := by
    simp [f,gamma,slope_ne]
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (rest,Pressure.slope i))) δ hδ
  have small (a : ℝ) : ∀ᶠ ε in 𝓝 (0:ℝ), a*ε < ρ :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (small B),
    eventually_nhdsWithin_of_eventually_nhds (small C),self_mem_nhdsWithin] with ε hB hC hp u hu v hv
  have he : 0 < ε := hp
  have hd : dist (u,v/ε) (rest,Pressure.slope i) < ρ := by
    rw [Prod.dist_eq]
    apply max_lt
    · rw [dist_eq_norm]
      exact hu.trans_lt hB
    · rw [Real.dist_eq,div_sub' he.ne',abs_div,abs_of_pos he]
      refine lt_of_le_of_lt ?_ hC
      rw [div_le_iff₀ he]
      rw [mul_assoc,←pow_two]
      exact hv
  have h' := h hd
  rw [h₀,Real.dist_eq] at h'
  have eq : f (u,v/ε) = v*(gamma*u p)/(ε*Pressure.slope i) := by simp only [f]; ring
  rwa [eq] at h'

theorem center_slope (B : ℝ) (C : Family → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {η D r T U τ a x K}, Ready ε η D r C T U τ a x →
      Control ε K B → ∀ i (P : PressureJets i U ((timingData i).time ε-η) (τ i) (a i)),
        |P.μ (ε*Pressure.slope i) (τ i,a i)-1| < δ := by
  have hs := eventually_all.mpr fun i => close_slope i B (C i) δ hδ
  filter_upwards [hs] with ε he η D r T U τ a x K h c i P
  obtain ⟨ch⟩ := incoming_chart h i
  rw [PressureJets.μ,P.value_at_contact ch (on_band h i ch) (contact h i ch)]
  exact he i _ (pressure_close h c ch) _ (main_estimate h ch)

theorem vertical_pressure (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (P : PressureJets i U ((timingData i).time ε-η) (τ i) (a i))
    (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (k : ℕ) (hk : k ≤ 6) :
    |P.F k 0 (s,a i)-P.F k 0 (τ i,a i)| ≤ B*ε^3*(2*η) := by
  have ht := right_mem_Ioc.mpr (show (timingData i).time ε - η < τ i from hs.1.trans_le hs.2)
  have he := (convex_Ioc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => P.F k 0 (u,a i)) (f' := fun u => P.F k 1 (u,a i))
    (fun _ hu => P.trace.time_derivative hu (middle _) k 0)
    (fun u hu => by rw [Real.norm_eq_abs]
                    exact (pressure_bounds h c P (q := (u,a i)) ⟨hu,middle _⟩ k 0 hk).2) ht hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2)] at he
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (h.formation.hit i).trace
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.1,hit.early])
    (mul_nonneg c.cost.le (pow_nonneg c.pos.le _)))

theorem horizontal_pressure (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (P : PressureJets i U ((timingData i).time ε-η) (τ i) (a i))
    (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hy : y ∈ inner (a i)) :
    |P.F 1 0 (s,y)-P.F 1 0 (s,a i)| ≤ B*ε*|y-a i| := by
  have he := (convex_Ioo (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => P.F 1 0 (s,z)) (f' := fun z => P.F 2 0 (s,z))
    (fun _ hz => (P.trace.label_derivative hs hz 1 0).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]
                    exact (pressure_bounds h c P (q := (s,z)) ⟨hs,hz⟩ 1 0 (by decide)).1)
    (middle _) hy
  simpa only [Real.norm_eq_abs] using he

end MHDFourCusp.Terminal
end
