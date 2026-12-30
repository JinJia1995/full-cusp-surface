import MHDFourCusp.TiltedCurlPaidIdentity

/-!
# A bound on the test side of the normal curl

Use the corrected scalar product on both factors to keep its two
clock inverses in the prescribed order. The resulting pointwise
constant depends on the metric norm, with no inverse metric norm.
The longitudinal column of a packed word then costs exactly the
weak state factor. We keep its square root of J explicit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

private theorem dual_pair (A : LocalEnergy.Form State) (L : PressureEnergy.Mat)
    (hpos : ∀ z, 0 ≤ A z (L z)) (hsym : ∀ z w, A w (L z) = A z (L w))
    (x y : State) {u v B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : A x (L x) ≤ 6*B*u^2) (hy : A y (L y) ≤ 2*B*v^2) :
    |2 * A x (L y)| ≤ 8*B*u*v := by
  have hp := hpos (v • x + u • y)
  have hm := hpos (v • x - u • y)
  simp only [map_add,map_sub,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    hsym x y] at hp hm
  have h₁ := mul_le_mul_of_nonneg_left hx (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_left hy (sq_nonneg u)
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  rw [← abs_of_pos (mul_pos hu hv), ← abs_mul, abs_of_pos (mul_pos hu hv)]
  exact abs_le.mpr ⟨by linarith only [hp,h₁,h₂], by linarith only [hm,h₁,h₂]⟩

/-- The bound survives a singular normal matrix. The inverse here is
only that of the tilted time matrix. -/
theorem lowerWork_norm (G : Graph) (W : Point → Col) (p : Point)
    (a : Axis → ℝ) (E : State)
    (hu : G.fields.U p ∈ Ω)
    (hs : ∀ i : Axis, PressureEnergy.axis (G.fields.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |G.fields.m p| *
      PressureEnergy.bound (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2) :
    |lowerWork G W p a E| ≤ 8 * ‖G.fields.A p‖ * ‖G.Z W p‖ * ‖E‖ := by
  let f := G.fields
  let K := f.lowerClockMatrix p a
  let N := K - f.m p • f.M p
  let L := Ring.inverse K
  let z := G.Z W p
  change |2 * f.A p (N z) (L E)| ≤ 8 * ‖f.A p‖ * ‖z‖ * ‖E‖
  by_cases hz : z = 0
  · simp [hz]
  by_cases hE : E = 0
  · simp [hE]
  have hR (v : State) : K (L v) = v :=
    (f.lowerClockMatrix_ringInverse p a hu hs ha v).2
  have hp (v : State) : 0 ≤ f.A p v (L v) :=
    (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg hu v)).trans
      (f.lowerClockInverse_damping p a hu hs ha L hR v)
  have hy (v w : State) : f.A p w (L v) = f.A p v (L w) :=
    (metric_comm _ _ _).trans (f.lower_inverse_metric_adj p a hu L hR v w)
  have he : f.A p E E ≤ ‖f.A p‖ * ‖E‖^2 := by
    have h := (f.A p).le_opNorm₂ E E
    rw [Real.norm_eq_abs,mul_assoc,← sq] at h
    exact (le_abs_self _).trans h
  refine dual_pair (f.A p) L hp hy (N z) E (norm_pos_iff.mpr hz)
    (norm_pos_iff.mpr hE) (f.lower_nonJ_dual_source p a hu hs ha hm L hR z) ?_
  have h := f.lowerClockInverse_upper p a hu hs ha L hR E
  linarith only [h,he,mul_nonneg (norm_nonneg (f.A p)) (sq_nonneg ‖E‖)]

def curlColumnCost (P : ℝ) := P + 2*P*(1+P)

/-- The scaling absorbs the slope factor in the definition of Y. -/
theorem curl_column_norm (b : PressureEnergy.Coeff) (w : Q) {ε P : ℝ}
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hP : 0 ≤ P)
    (hM : ‖b.M‖ ≤ P) (hC : ∀ i, ‖b.C i‖ ≤ P) (hV : ‖b.V‖ ≤ P*ε^2) :
    ‖b.Z (StripNorm.column w)‖ ≤ curlColumnCost P * ‖SmallDensity.scaled ε w‖ := by
  let x := StripNorm.column w
  let z := SmallDensity.scaled ε w
  have hx : ‖x.v‖ ≤ ‖z‖ :=
    (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hw (i : Axis) : ‖x.w i‖ ≤ ‖z‖ :=
    (norm_le_pi_norm z.2.2.2 i).trans
      ((norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z)))
  have hk (i : Axis) : ε * |x.k i| ≤ ‖z‖ := by
    have h : ‖z.2.1.2 i‖ ≤ ‖z‖ :=
      (norm_le_pi_norm z.2.1.2 i).trans
        ((norm_snd_le z.2.1).trans ((norm_fst_le z.2).trans (norm_snd_le z)))
    change ‖ε * x.k i‖ ≤ _ at h
    rwa [Real.norm_eq_abs,abs_mul,abs_of_nonneg he] at h
  have hy (i : Axis) : ‖b.Y x i‖ ≤ (1+P)*‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
    apply add_le_add (hw i)
    calc
      _ ≤ |x.k i| * (P*ε^2) := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
      _ = P * (ε * (ε * |x.k i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (mul_nonneg he (abs_nonneg _)) he₁).trans (hk i)) hP
  have hsum : ‖∑ i, b.C i (b.Y x i)‖ ≤ ∑ _ : Axis, P * ((1+P)*‖z‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ((b.C i).le_opNorm _).trans
      (mul_le_mul (hC i) (hy i) (norm_nonneg _) hP))
  change ‖b.M x.v + ∑ i, b.C i (b.Y x i)‖ ≤ curlColumnCost P * ‖z‖
  refine (norm_add_le _ _).trans ((add_le_add
    ((b.M.le_opNorm _).trans (mul_le_mul hM hx (norm_nonneg _) hP)) hsum).trans_eq ?_)
  rw [Fin.sum_univ_two,curlColumnCost]
  ring

theorem entrance_curl_test (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (ht : t dt = 1) (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hlen : 0 < α.length) (hα : α.length ≤ N)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (cut : ℝ → ℝ) (ν : ℝ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    m ^ power α * (Real.sqrt (q.J p) * ‖G.Z W p‖) ≤
      curlColumnCost P * pulledScaledSize q F ε N m x := by
  intro F p G W
  let z := pulledStateJet q F α x
  have hP := zero_le_one.trans h.one
  have hc : 0 ≤ curlColumnCost P := by unfold curlColumnCost; positivity
  have hcol : W p = StripNorm.column z :=
    (entranceWordColumn_germ q t d₀ g α x ht hi).self_of_nhds
  have hZ : ‖G.Z W p‖ ≤ curlColumnCost P * ‖SmallDensity.scaled ε z‖ := by
    change ‖(G.c p).Z (W p)‖ ≤ _
    rw [hcol]
    exact curl_column_norm (G.c p) z he he₁ hP h.M h.C h.V
  have hs := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmJ) hJ1 hlen hα).2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hm.le _)).trans ?_
  rw [mul_left_comm (Real.sqrt _), mul_left_comm (m ^ power α)]
  exact mul_le_mul_of_nonneg_left hs hc

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
