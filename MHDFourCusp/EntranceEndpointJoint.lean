import MHDFourCusp.EntranceEndpointNativeRemainderPaid
import MHDFourCusp.EntranceEndpointNativePaid
import MHDFourCusp.EntranceEndpointClockPaid

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The entire one-clock endpoint in the real fine state current.
Only the native linear state term is measured against the unweighted
highest-order state square. The remaining terms have integrable losses. -/
theorem entrance_endpoint_joint_fine
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K K₀ : Set Q}
    (hKC : IsCompact K) (hK₀ : IsCompact K₀)
    (hU : 1 ≤ U) (hD : 1 ≤ D₀)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z)
    (hrK₀ : ∀ z ∈ K₀, (symbols e).RegularAt z) :
    ∃ Cs Cg Cn Cc : ℝ, 0 ≤ Cs ∧ 0 ≤ Cg ∧ 0 ≤ Cn ∧ 0 ≤ Cc ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε M L G A₁ Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    z x ∈ K₀ → SmallCoefficient.Low q p ε D₀ →
    0 < α.length → α.length = N → 1 ≤ power α → t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let P := entrancePressureOperator q t d₀ g
    let E := g x • frozenFineTest (c q p)
      (jet α (forcing q.e ∘ z) x - jet α P x (gradient z x))
    let E₀ := A q p V.1 V.1 + ∑ i, A q p (V.2 i) (V.2 i)
    let CE := (2*M+1) * ((2*M+1)*M*(2*M+1))
    let cN := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    let C := 6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L)*S *
      (G*‖fineTestMap cN‖*S))
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ i, 2*A q p (V.2 i) (E.2 i)| ≤
      (3*A₁*(G*ε*nativeEndpointTestCost M*Cs)*((1+CE)*L)) * (m ^ (2*power α)*E₀) +
      C * (ε*m ^ (-(1/2 : ℝ))*Cg + m ^ (-(2/5 : ℝ))*(ε*Cn+Γ*Cc)) := by
  obtain ⟨Cs,hCs,hstate⟩ := entrance_endpoint_native_state_paid e D₀ hK₀ hD hrK₀
  obtain ⟨Cg,Cn,hCg,hCn,hrest⟩ :=
    entrance_endpoint_native_remainder_paid e N U D₀ hKC hU hD hrK
  obtain ⟨Cc,hCc,hclock⟩ := entrance_endpoint_clock_paid e N U hKC hU hrK
  refine ⟨Cs,Cg,Cn,Cc,hCs,hCg,hCn,hCc,?_⟩
  intro q t d₀ g x α m ε M L G A₁ Γ F p z zN a hm hmin hJ he he₁ heq hTest hK
    hzK hGrad hα hN hp ht hb hy h0 hdb hv hi hs hz hg ha hr hLow hΓ hClock hG hA₁ hform
    H V P E E₀ CE cN S C
  let ξ := gradient (state q) p
  let D := fun y => forcing q.e y - operator q.e y ξ
  let b := fun y => physicalTiltedArrayCLM (g y) (a y) (gradient z x)
  let O := operator q.e ∘ z
  let E₁ := g x • frozenFineTest (c q p)
    (leading q.e (z x) ξ (Frame.H (Fin 2) State (jet α z x)))
  let E₂ := g x • (frozenFineTest (c q p) (jet α (D ∘ z) x) -
    frozenFineTest (c q p) (leading q.e (z x) ξ (Frame.H (Fin 2) State (jet α z x))))
  let E₃ := g x • frozenFineTest (c q p) (interior 0 α O b x)
  let W := fun X : TestBlock => 2*A q p V.1 X.1 + ∑ i, 2*A q p (V.2 i) (X.2 i)
  let r := m ^ (2*power α)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hE : E = E₁ + E₂ - E₃ := by
    unfold E
    rw [entrance_endpoint_native q t d₀ g x α ht hb hy hg h0 hdb hi.self_of_nhds.1 hs hz ha]
    change g x • frozenFineTest (c q p) (jet α (D ∘ z) x - interior 0 α O b x) = _
    simp only [E₁,E₂,E₃, ← fineTestMap_apply,map_sub,smul_sub]
    abel
  have hWa (X Y : TestBlock) : W (X+Y) = W X + W Y := by
    simp only [W,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    ring
  have hWm (X Y : TestBlock) : W (X-Y) = W X - W Y := by
    simp only [W,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib]
    ring
  have p₁ := hstate q t d₀ g x α ε G A₁ M L hJ he he₁ heq hzK hGrad hTest hK
    ht hv hi hz hG hA₁ hform
  have p₂ := hrest q t d₀ g x α m ε M L G A₁ hm hmin hJ he he₁ heq hTest hK
    hα hN hp ht hv hi hz hr hLow hGrad hG hA₁ hform
  have p₃ := hclock q t d₀ g x α m ε M L G A₁ Γ hm hmin hJ he he₁ heq hTest hK
    hα hN hp ht hv hi hz hg ha hr hLow hΓ hClock hG hA₁ hform
  have b₁ : |W E₁| ≤ (3*A₁*(G*ε*nativeEndpointTestCost M*Cs)*((1+CE)*L))*E₀ := p₁
  have b₂ : r*|W E₂| ≤ C*(ε*m ^ (-(1/2 : ℝ))*Cg + m ^ (-(2/5 : ℝ))*(ε*Cn)) := by
    change r*|W E₂| ≤ _ at p₂
    exact p₂.trans_eq (by dsimp only [C]; ring)
  have b₃ : r*|W E₃| ≤ C*(m ^ (-(2/5 : ℝ))*(Γ*Cc)) := by
    change r*|W E₃| ≤ _ at p₃
    exact p₃.trans_eq (by dsimp only [C]; ring)
  have hAbs : |W E₁+W E₂-W E₃| ≤ |W E₁+W E₂| + |W E₃| := by
    simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le (W E₁+W E₂) (-W E₃))
  change r*|W E| ≤ _
  rw [hE,hWm,hWa]
  calc
    _ ≤ r*(|W E₁|+|W E₂|+|W E₃|) :=
      mul_le_mul_of_nonneg_left
        (hAbs.trans (add_le_add_right (abs_add_le (W E₁) (W E₂)) _)) hr₀
    _ = r*|W E₁| + r*|W E₂| + r*|W E₃| := by ring
    _ ≤ _ := (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b₁ hr₀) b₂) b₃).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_endpoint_joint_fine
