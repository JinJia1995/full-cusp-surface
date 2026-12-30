import MHDFourCusp.TiltedCurlPaidSideLetter
import MHDFourCusp.TestedCurlPair

/-!
# Both transverse curls of the physical entrance column

Project the differentiated packed word onto K and W. The uncommuted
spatial compatibility equations cancel the principal derivatives.
What remains consists of two clock commutators per component.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

private theorem project_side_step {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : Point → Q} {x : Point} (hz : ContDiffAt ℝ ∞ z x)
    (P : Q →L[ℝ] Y) (α : Word) (j : Index) :
    P (step j (jet α z) x) = step j (jet α (P ∘ z)) x := by
  have hp : ContDiffAt ℝ ∞ (P ∘ z) x := (contDiffAt_const (c := P)).clm_apply hz
  rw [← commute hz, ← commute hp, ← jet_cons, ← jet_cons]
  exact (jet_linear hz P _).symm

private theorem project_divided {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : Point → Q} {x : Point} (hz : ContDiffAt ℝ ∞ z x)
    (P : Q →L[ℝ] Y) (α : Word) (i : Index) (l : Point → ℝ) :
    P (dividedClockStep l i (jet α z) x) =
      dividedClockStep l i (jet α (P ∘ z)) x := by
  unfold dividedClockStep
  rw [map_sub,map_smul,project_side_step hz,project_side_step hz]

theorem entrance_side_curl_eq
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i j : Axis)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ j, ContDiffAt ℝ ∞ (entranceClockSlope t g j) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let X := Graph.diff (entranceWordColumn q t d₀ g α) (F x)
    let l := entranceClockSlope t g
    transverseCurlK X i j =
      lowerClock (l i) α (step none (q.K j ∘ F)) x -
      lowerClock (l j) α (step none (q.K i ∘ F)) x ∧
    (X (.y i)).w j - (X (.y j)).w i =
      lowerClock (l i) α (step none (q.W j ∘ F)) x -
      lowerClock (l j) α (step none (q.W i ∘ F)) x := by
  intro F X l
  let H := nativeAffineWord t d₀ g α (state q)
  have hk (e : Axis) : ContDiffAt ℝ ∞ (q.K e ∘ F) x :=
    (contDiffAt_const (c := curlSideK e)).clm_apply hz
  have hw (e : Axis) : ContDiffAt ℝ ∞ (q.W e ∘ F) x :=
    (contDiffAt_const (c := curlSideW e)).clm_apply hz
  obtain ⟨_,hK,hW⟩ := affine_clock_native_curl_germs q t d₀ g x ht hb hy hg hv
  obtain ⟨hg₁,hg₂,hg₃,_⟩ := hg.self_of_nhds
  have hs (e : Axis) : D (dy e) H (F x) =
      dividedClockStep (l e) (sideIndex e) (jet α (state q ∘ F)) x :=
    (native_affine_word_steps t d₀ g α x (state q) e ht hb (hy e) hg₁ hg₂ hg₃ hi hd).2.2
  have hX (e : Axis) :
      X (.y e) = StripNorm.column (gradient H (F x) (index (.y e))) :=
    column_diff hd (.y e)
  constructor
  · rw [transverseCurlK,hX,hX]
    change curlSideK j (D (dy i) H (F x)) - curlSideK i (D (dy j) H (F x)) = _
    rw [hs,hs,project_divided hz,project_divided hz]
    exact divided_side_curl _ _ _ _ _ _ α (hl i) (hl j) (hk i) (hk j) (hK i j)
  · rw [hX,hX]
    change curlSideW j (D (dy i) H (F x)) - curlSideW i (D (dy j) H (F x)) = _
    rw [hs,hs,project_divided hz,project_divided hz]
    exact divided_side_curl _ _ _ _ _ _ α (hl i) (hl j) (hw i) (hw j) (hW i j)

private theorem pair_sum_cost {u r T : ℝ} (d : Axis → Axis → ℝ)
    (h : ∀ i j, u * (r * d i j) ≤ 2*T) :
    u * (r * ∑ i, ∑ j, d i j) ≤ 8*T := by
  simp only [Fin.sum_univ_two,mul_add]
  linarith only [h 0 0,h 0 1,h 1 0,h 1 1]

/-- Actual K and W differences. The zero in the normal slot keeps
this estimate independent of how the normal row is tested. -/
theorem entrance_side_curl_source
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m ε : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) :
    let F := affineClock t d₀ g
    let X := Graph.diff (entranceWordColumn q t d₀ g α) (F x)
    let k := transverseCurlK X
    let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
    m ^ (power α + 3/10) * curlSize (q.J (F x)) ε 0 k w ≤
      (16 * (2:ℝ)^N) * (normalClockSize t g N x * pulledScaledSize q F ε N m x) := by
  intro F X k w
  let Γ := normalClockSize t g N x
  let u := m ^ (power α + 3/10)
  let T := (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)
  let r := Real.sqrt (q.J (F x))
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨hv,hz,hd⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hl := normal_curl_slope_smooth t hg hi.self_of_nhds.1
  have hdiff := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hg' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0 := by
    filter_upwards [hdiff,h₀,hb₀,hi] with z hd' h₁ h₂ h₃
    exact ⟨hd'.differentiableAt le_rfl,h₁,h₂,h₃.1⟩
  have hid (i j : Axis) :=
    entrance_side_curl_eq q t d₀ g x α i j ht hb hy hg' hv hi hl hz (hd α)
  have hbnd (i j : Axis) :=
    side_clock_projections q F x α N m ε Γ (entranceClockSlope t g i) j hm he
      (normalClockSize_nonneg t g N x) hmJ hJ1 hα hz (hl i) (clock_letter_bound t g N x i)
  have hk (i j : Axis) : u * (ε * |k i j|) ≤ 2*T := by
    have hk' := (hid i j).1
    change k i j = _ at hk'
    rw [hk']
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_sub _ _) he) hu).trans ?_
    rw [mul_add,mul_add,two_mul]
    exact add_le_add (hbnd i j).1 (hbnd j i).1
  have hw (i j : Axis) : u * (r * ‖w i j‖) ≤ 2*T := by
    have hw' := (hid i j).2
    change w i j = _ at hw'
    rw [hw']
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr) hu).trans ?_
    rw [mul_add,mul_add,two_mul]
    exact add_le_add (hbnd i j).2 (hbnd j i).2
  simp only [curlSize,Pi.zero_apply,abs_zero,Finset.sum_const_zero,mul_zero,zero_add]
  rw [mul_add]
  exact (add_le_add (pair_sum_cost (fun i j => |k i j|) hk)
    (pair_sum_cost (fun i j => ‖w i j‖) hw)).trans_eq (by unfold T Γ; ring)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
