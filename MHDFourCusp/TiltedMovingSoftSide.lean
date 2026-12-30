import MHDFourCusp.TiltedMovingPlain
import MHDFourCusp.TiltedCurlPaidSideSource

/-!
# Transverse curl under the two independent bounds on weight and spacing
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open Joint.Higher (plainSize plain_geometry_and_state)
open scoped ContDiff

private theorem scalar_letter_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (l : Point → ℝ) {x : Point} (hl : ContDiffAt ℝ ∞ l x) (β : Word) (y : Y) :
    ‖jet β (clockScalar (F := Y) l) x y‖ = |jet β l x| * ‖y‖ := by
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Y)
  have he : jet β (clockScalar (F := Y) l) x = jet β l x • ContinuousLinearMap.id ℝ Y :=
    jet_linear hl M β
  rw [he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    norm_smul,Real.norm_eq_abs]

/-- One bound for either of the two projections. -/
private theorem side_letter_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Q →L[ℝ] Y) (l : Point → ℝ) (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ r : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hl : ContDiffAt ℝ ∞ l x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N → |jet β l x| ≤ Γ)
    (hproj : ∀ γ : Word, 0 < γ.length → γ.length ≤ N →
      m ^ power γ * (r * ‖P (pulledStateJet q F γ x)‖) ≤ plainSize q F ε N m x) :
    m ^ (power α + 3/10) *
      (r * ‖lowerClock l α (step none (P ∘ (state q ∘ F))) x‖) ≤
      (2:ℝ)^N * (Γ * plainSize q F ε N m x) := by
  let w := m ^ (power α + 3/10)
  let S := plainSize q F ε N m x
  let R := step none (P ∘ (state q ∘ F))
  let T := fun a : Word × Word => jet a.1 (clockScalar (F := Y) l) x (jet a.2 R x)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hterm (a : Word × Word) (ha : a ∈ Commutator.splits 1 α) :
      (w * r) * ‖T a‖ ≤ Γ * S := by
    obtain ⟨β,γ⟩ := a
    change (β,γ) ∈ Commutator.splits 1 α at ha
    have hh := Commutator.order_of_split ha
    change 1 ≤ β.length ∧ β.length + γ.length = α.length at hh
    have hn : (none :: γ).length ≤ N := by simp only [List.length_cons]; omega
    have hp : w ≤ m ^ power (none :: γ) :=
      Real.rpow_le_rpow_of_exponent_ge hm hm₁
        ((curl_restore_power ha).trans (add_le_add le_rfl (curlShift_le α)))
    have hletter : jet γ R x = P (pulledStateJet q F (none :: γ) x) := by
      unfold R
      rw [← jet_cons]
      exact jet_linear hf P _
    have hd : w * (r * ‖jet γ R x‖) ≤ S := by
      rw [hletter]
      exact (mul_le_mul_of_nonneg_right hp (mul_nonneg hr (norm_nonneg _))).trans
        (hproj _ (by simp) hn)
    change w * r * ‖jet β (clockScalar (F := Y) l) x (jet γ R x)‖ ≤ _
    rw [scalar_letter_at l hl]
    calc
      _ = |jet β l x| * (w * (r * ‖jet γ R x‖)) := by ring
      _ ≤ _ := mul_le_mul (hclock β hh.1 (by omega)) hd
        (mul_nonneg hw (mul_nonneg hr (norm_nonneg _))) hΓ
  have hsum := Recovery.Product.sum_le (Commutator.splits 1 α) T (mul_nonneg hw hr) hterm
  have hc : ((Commutator.splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
  rw [mul_assoc] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ hS))

theorem side_projections_at (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ : ℝ) (l : Point → ℝ) (j : Axis)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hl : ContDiffAt ℝ ∞ l x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N → |jet β l x| ≤ Γ) :
    let u := m ^ (power α + 3/10)
    let T := (2:ℝ)^N * (Γ * plainSize q F ε N m x)
    u * (ε * |lowerClock l α (step none (q.K j ∘ F)) x|) ≤ T ∧
    u * (Real.sqrt (q.J (F x)) * ‖lowerClock l α (step none (q.W j ∘ F)) x‖) ≤ T := by
  intro u T
  have hp (γ : Word) (hγ : 0 < γ.length) (hn : γ.length ≤ N) :=
    plain_geometry_and_state q F ε x hm hmJ hJ1 hγ hn
  constructor
  · rw [← Real.norm_eq_abs]
    refine side_letter_at (curlSideK j) l q F x α N m ε Γ ε hm hm₁
      he hΓ hα hf hl hclock ?_
    intro γ hγ hn
    let w := pulledStateJet q F γ x
    let z := SmallDensity.scaled ε w
    have h : ε * ‖curlSideK j w‖ ≤ ‖z - Frame.πH (Fin 2) State z‖ := by
      rw [Frame.complement]
      have h₁ : ‖z.2.1.2 j‖ ≤ ‖(z.1,z.2.1,(0:H))‖ :=
        (norm_le_pi_norm z.2.1.2 j).trans ((norm_snd_le z.2.1).trans
          ((norm_fst_le (z.2.1,(0:H))).trans (norm_snd_le (z.1,z.2.1,(0:H)))))
      change ‖ε • curlSideK j w‖ ≤ _ at h₁
      rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg he] at h₁
    exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le _)).trans (hp γ hγ hn).1
  · refine side_letter_at (curlSideW j) l q F x α N m ε Γ (Real.sqrt (q.J (F x)))
      hm hm₁ (Real.sqrt_nonneg _) hΓ hα hf hl hclock ?_
    intro γ hγ hn
    let w := pulledStateJet q F γ x
    let z := SmallDensity.scaled ε w
    have h : ‖curlSideW j w‖ ≤ ‖z‖ :=
      (norm_le_pi_norm z.2.2.2 j).trans
        ((norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z)))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hm.le _)).trans (hp γ hγ hn).2

private theorem side_pair_cost {u r T : ℝ} (d : Axis → Axis → ℝ)
    (h : ∀ i j, u * (r * d i j) ≤ 2*T) :
    u * (r * ∑ i, ∑ j, d i j) ≤ 8*T := by
  simp only [Fin.sum_univ_two,mul_add]
  linarith only [h 0 0,h 0 1,h 1 0,h 1 1]

/-- Actual K and W differences. The zero in the normal slot keeps
this estimate independent of how the normal row is tested. -/
theorem side_curl_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m ε : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) :
    let F := affineClock t d₀ g
    let X := Graph.diff (entranceWordColumn q t d₀ g α) (F x)
    let k := transverseCurlK X
    let w := fun i j => (X (.y i)).w j - (X (.y j)).w i
    m ^ (power α + 3/10) * curlSize (q.J (F x)) ε 0 k w ≤
      (16 * (2:ℝ)^N) * (normalClockSize t g N x * plainSize q F ε N m x) := by
  intro F X k w
  let Γ := normalClockSize t g N x
  let u := m ^ (power α + 3/10)
  let T := (2:ℝ)^N * (Γ * plainSize q F ε N m x)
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
    side_projections_at q F x α N m ε Γ (entranceClockSlope t g i) j hm he
      (normalClockSize_nonneg t g N x) hm₁ hmJ hJ1 hα hz (hl i) (clock_letter_bound t g N x i)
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
  exact (add_le_add (side_pair_cost (fun i j => |k i j|) hk)
    (side_pair_cost (fun i j => ‖w i j‖) hw)).trans_eq (by unfold T Γ; ring)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.side_projections_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.side_curl_at
