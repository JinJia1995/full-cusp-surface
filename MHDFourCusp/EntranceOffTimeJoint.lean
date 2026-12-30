import MHDFourCusp.EntranceOffTimeSplit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The state work of the actual off-time singleton. The derivative
of the physical spacing, the slope derivative, and the intercept
derivative are paired with the same highest-order state. -/
theorem entrance_offtime_joint_fine
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i : Index) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L K₀ K₁ K₂ B H₁ G A₁ : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hiα : i ∈ α) (hN : α.length = N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) (hA₁ : 0 ≤ A₁)
    (hform : ∀ y z, |A q (affineClock t d₀ g x) y z| ≤ A₁ * (‖y‖ * ‖z‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    PressureWord.Smooth q p → 0 ≤ H₁ →
    ‖slopeOp e (θ x)‖ ≤ K₀ →
    |step i (q.J ∘ F) x| ≤ H₁ * Real.sqrt (q.J p) →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K₁ →
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₂ →
    ‖step i θ x‖ ≤ B →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F (none :: α.erase i) x
    let E := g x • (-(α.count i : ℝ) • frozenFineCLM (c q p)
      (fine (step i (entrancePressureOperator q t d₀ g) x (Pi.single none w))))
    let T := G * (α.count i : ℝ) * ‖frozenFineCLM ((symbols e).coeff (θ x).1)‖
    let S := pulledScaledSize q F ε N m x
    let D₀ := 6*A₁*(Real.sqrt (L*StripNorm.testedCost M L)*S)
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
      m ^ (-(4/5 : ℝ)) * (D₀*((T*H₁*K₀ + T*K₂*B)*S)) +
        m ^ (-(3/10 : ℝ)) * (D₀*(T*K₁*B*S)) := by
  intro F p z a θ hs hH₁ hK₀ hJd hK₁ hK₂ hB H V w E T S D₀
  let b := q.J p
  let X := frozenFineCLM (c q p)
  let J := q.J ∘ F
  let C := fun y => actualTimeSlope q.e (z y) (g y) (a y) w
  let I := fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w
  let e0 := g x • (-(α.count i : ℝ) • step i J x • X (C x))
  let e1 := g x • (-(α.count i : ℝ) • X (step i C x))
  let e2 := g x • (-(α.count i : ℝ) • X (step i I x))
  let W := fun U : TestBlock => 2*A q p V.1 U.1 + ∑ j, 2*A q p (V.2 j) (U.2 j)
  let mα := m ^ (2*power α)
  have hmα : 0 ≤ mα := Real.rpow_nonneg hm.le _
  have hb : 0 ≤ b := (hm.trans_le hmin).le
  have hJg : (fun y => (z y).2.1.1) = J := rfl
  have hE : E = e0 + b • e1 + e2 := by
    unfold E e0 e1 e2
    rw [entrance_fine_time_direction_split q t d₀ g x i w hs hq hg hi.self_of_nhds.1 ha]
    change g x • (-(α.count i : ℝ) • X (step i J x • C x + b • step i C x + step i I x)) = _
    simp only [map_add, map_smul, smul_add, smul_smul]
    congr 2
    ring
  have hW : W E = W e0 + b * W e1 + W e2 := by
    rw [hE]
    simp only [W, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    simp only [mul_add, ← Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have p0 := entrance_offtime_spacing_hit q t d₀ g x α i N m hm hmin hJ he he₁ heq hTest hK
    hiα hN ht hv hi hq hr.self_of_nhds hG hH₁ hA₁ hform hK₀ hJd
  have p1 := entrance_offtime_slope_actual_pair q t d₀ g x α i N m hm hmin hJ he he₁ heq hTest hK
    hiα hN ht hv hi hq hg ha hr hG hA₁ hform hK₁ hB
  have p2 := entrance_offtime_intercept_actual_pair q t d₀ g x α i N m hm hmin hJ he he₁ heq hTest hK
    hiα hN ht hv hi hq hg ha hr hG hA₁ hform hK₂ hB
  have p0' : mα * |W e0| ≤ m ^ (-(4/5 : ℝ)) * (D₀*(T*H₁*K₀*S)) := by
    change mα * |W e0| ≤ _ at p0
    convert p0 using 1
    dsimp only [D₀,T]
    ring
  have p1' : mα * (b * |W e1|) ≤ m ^ (-(3/10 : ℝ)) * (D₀*(T*K₁*B*S)) := by
    change mα * (b * |W e1|) ≤ _ at p1
    convert p1 using 1
    dsimp only [D₀,T]
    ring
  have p2' : mα * |W e2| ≤ m ^ (-(4/5 : ℝ)) * (D₀*(T*K₂*B*S)) := by
    change mα * |W e2| ≤ _ at p2
    convert p2 using 1
    dsimp only [D₀,T]
    ring
  change mα * |W E| ≤ _
  rw [hW]
  calc
    _ ≤ mα * (|W e0| + b * |W e1| + |W e2|) := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right
        ((abs_add_le _ _).trans_eq ?_) _)) hmα
      rw [abs_mul,abs_of_nonneg hb]
    _ = mα*|W e0| + mα*(b*|W e1|) + mα*|W e2| := by ring
    _ ≤ _ := (add_le_add (add_le_add p0' p1') p2').trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_offtime_joint_fine
