import MHDFourCusp.TiltedMovingSoftSlot
import MHDFourCusp.TiltedCurlPaidEstimate

/-!
# Curl commutators at the reduced weight

The physical normal curl comes from the same differentiated field
as in the lower test. One half-power of the actual spacing and the
clock shift pay for it. There is no use of a top inverse summand.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

open Joint.Higher (plainSize plain_geometry_and_state)

private theorem clock_scalar_at (l : Point → ℝ) {x : Point}
    (hl : ContDiffAt ℝ ∞ l x) (β : Word) (u : ℝ) :
    jet β (clockScalar (F := ℝ) l) x u = jet β l x * u := by
  let P := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have he : jet β (clockScalar (F := ℝ) l) x = P (jet β l x) := jet_linear hl P β
  rw [he]
  rfl

private theorem spacing_hit_at (q : Chart) (F : Point → Point) (x : Point)
    (γ : Word) (N : ℕ) (m ε : ℝ) (hm : 0 < m) (he : 0 ≤ ε)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hf : ContDiffAt ℝ ∞ (state q ∘ F) x) (hn : (none :: γ).length ≤ N) :
    m ^ power (none :: γ) * (ε * |jet γ (step none (q.J ∘ F)) x|) ≤
      plainSize q F ε N m x := by
  let w := pulledStateJet q F (none :: γ) x
  let z := SmallDensity.scaled ε w
  let j := (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp (Frame.G (Fin 2) State)
  have heq : jet γ (step none (q.J ∘ F)) x = w.2.1.1 := by
    rw [← jet_cons]
    exact jet_linear hf j (none :: γ)
  have hz : ε * |w.2.1.1| ≤ ‖z - Frame.πH (Fin 2) State z‖ := by
    rw [Frame.complement]
    have h : ‖z.2.1.1‖ ≤ ‖(z.1,z.2.1,(0 : H))‖ :=
      (norm_fst_le z.2.1).trans
        ((norm_fst_le (z.2.1,(0 : H))).trans (norm_snd_le (z.1,z.2.1,(0 : H))))
    change  ‖ε * w.2.1.1‖ ≤ _ at h
    rwa [Real.norm_eq_abs,abs_mul,abs_of_nonneg he] at h
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hm.le _)).trans
    (plain_geometry_and_state q F ε x hm hJ hJ1 (by simp) hn).1

theorem normal_clock_at (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ : ℝ) (l : Point → ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hl : ContDiffAt ℝ ∞ l x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N → |jet β l x| ≤ Γ) :
    m ^ (power α + curlShift α) * (ε * |lowerClock l α (step none (q.J ∘ F)) x|) ≤
      (2:ℝ)^N * (Γ * plainSize q F ε N m x) := by
  let w := m ^ (power α + curlShift α)
  let S := plainSize q F ε N m x
  let T := fun a : Word × Word => jet a.1 (clockScalar (F := ℝ) l) x
    (jet a.2 (step none (q.J ∘ F)) x)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hterm (a : Word × Word) (ha : a ∈ Commutator.splits 1 α) :
      (w * ε) * ‖T a‖ ≤ Γ * S := by
    obtain ⟨β,γ⟩ := a
    change (β,γ) ∈ Commutator.splits 1 α at ha
    have hlength := Commutator.order_of_split ha
    change 1 ≤ β.length ∧ β.length + γ.length = α.length at hlength
    have hn : (none :: γ).length ≤ N := by simp only [List.length_cons]; omega
    have hp : w ≤ m ^ power (none :: γ) :=
      Real.rpow_le_rpow_of_exponent_ge hm hm₁ (curl_restore_power ha)
    let y := jet γ (step none (q.J ∘ F)) x
    have hd : w * (ε * |y|) ≤ S :=
      (mul_le_mul_of_nonneg_right hp (mul_nonneg he (abs_nonneg y))).trans
        (spacing_hit_at q F x γ N m ε hm he hmJ hJ1 hf hn)
    change w * ε * ‖jet β (clockScalar (F := ℝ) l) x y‖ ≤ _
    rw [clock_scalar_at l hl, Real.norm_eq_abs, abs_mul]
    calc
      _ = |jet β l x| * (w * (ε * |y|)) := by ring
      _ ≤ _ := mul_le_mul (hclock β hlength.1 (by omega)) hd
        (mul_nonneg hw (mul_nonneg he (abs_nonneg y))) hΓ
  have hsum := Recovery.Product.sum_le (Commutator.splits 1 α) T (mul_nonneg hw he) hterm
  have hc : ((Commutator.splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
  rw [mul_assoc, Real.norm_eq_abs] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ hS))

theorem normal_curl_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P Γ : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hclock : ∀ (i : Axis) (β : Word), 0 < β.length → β.length ≤ N →
      |jet β (entranceClockSlope t g i) x| ≤ Γ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    m ^ (power α + curlShift α) * ‖lowerNonJCurl (G.c p) (Graph.diff W p)‖ ≤
      2 * P^3 * ε * ((2:ℝ)^N * (Γ * plainSize q F ε N m x)) := by
  intro F p G W
  let X := Graph.diff W p
  let u := m ^ (power α + curlShift α)
  let T := (2:ℝ)^N * (Γ * plainSize q F ε N m x)
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hn (i : Axis) : u * (ε * |normalCurl X i|) ≤ T := by
    have hid : normalCurl X i =
        -lowerClock (entranceClockSlope t g i) α (step none (q.J ∘ F)) x :=
      entrance_normal_curl_eq q t d₀ g x α i ht hb hy hg hv hi (hl i) hz hd
    rw [hid, abs_neg]
    exact normal_clock_at q F x α N m ε Γ _ hm he hΓ hm₁ hmJ hJ1 hα hz (hl i) (hclock i)
  have hsum : u * (ε * ∑ i, |normalCurl X i|) ≤ 2*T := by
    rw [Fin.sum_univ_two, mul_add, mul_add, two_mul]
    exact add_le_add (hn 0) (hn 1)
  have hsource := lower_nonJ_curl_size (G.c p) X P ε hP h.M h.C h.V
  calc
    _ ≤ u * (P^3 * (ε^2 * ∑ i, |normalCurl X i|)) :=
      mul_le_mul_of_nonneg_left hsource hu
    _ = P^3 * ε * (u * (ε * ∑ i, |normalCurl X i|)) := by ring
    _ ≤ P^3 * ε * (2*T) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * P^3 * ε * T := by ring

private theorem paired_at {m ε P A Γ g J b s X Y S W : ℝ} {N : ℕ}
    (hm : 0 < m) (hA : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hw : W ≤ 8*A*X*(|g| * Y))
    (h₁ : m^b*(Real.sqrt J*X) ≤ curlColumnCost P * S)
    (h₂ : m^(b+s)*Y ≤ 2*P^3*ε*((2:ℝ)^N*(Γ*S))) :
    Real.sqrt J * m^s * ((m^b)^2 * W) ≤ |g| * ε * normalCurlCost N P A Γ * S^2 := by
  have hc : 0 ≤ curlColumnCost P * S :=
    (mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) hx)).trans h₁
  have hw' := mul_le_mul h₁ h₂ (mul_nonneg (Real.rpow_nonneg hm.le _) hy) hc
  calc
    _ ≤ Real.sqrt J * m^s * ((m^b)^2 * (8*A*X*(|g| * Y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) (by positivity)
    _ = 8*A * |g| * ((m^b*(Real.sqrt J*X)) * (m^(b+s)*Y)) := by
      rw [Real.rpow_add hm]
      ring
    _ ≤ 8*A * |g| * ((curlColumnCost P*S) * (2*P^3*ε*((2:ℝ)^N*(Γ*S)))) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by unfold normalCurlCost; ring

/-- Local bound with the spacing price left on the test side. -/
theorem curl_row_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m ε P Γ : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hΓ : 0 ≤ Γ)
    (hm₁ : m ≤ 1) (hmJ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hclock : ∀ (i : Axis) (β : Word), 0 < β.length → β.length ≤ N →
      |jet β (entranceClockSlope t g i) x| ≤ Γ)
    (hlen : 0 < α.length) (A : ℝ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    ‖f.A p‖ ≤ A →
    Real.sqrt (q.J p) * m ^ curlShift α *
      ((m ^ power α)^2 * |curlRow G W p a (g x)|) ≤
        |g x| * ε * normalCurlCost N P A Γ * (plainSize q F ε N m x)^2 := by
  intro F p G W f a hs ha hmult hA
  let E := lowerNonJCurl (G.c p) (Graph.diff W p)
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have h₁ := curl_test_at q t d₀ g x α N m ε P hm he he₁ ht hi hmJ hJ1 hlen hα h cut ν
  have h₂ := normal_curl_at q t d₀ g cut ν x α N m ε P Γ ht hb hy hg hv hi
    hl hz hd hm he hΓ hm₁ hmJ hJ1 hα h hclock
  have hw : |curlRow G W p a (g x)| ≤ 8*A*‖G.Z W p‖*(|g x| * ‖E‖) := by
    refine (lowerWork_norm G W p a (g x • E) hv.self_of_nhds.ambient hs ha hmult).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num)) (norm_nonneg _)) (by positivity)
  exact paired_at hm hA₀ (norm_nonneg (G.Z W p)) (norm_nonneg E) hw h₁ h₂


theorem curl_price_at {m w J W B : ℝ} (α : Word) (hm : 0 < m) (hmw : m ≤ w) (hw : w ≤ 1)
    (hj : m ≤ J) (hW : 0 ≤ W) (h : Real.sqrt J * w ^ curlShift α * W ≤ B) :
    W ≤ m ^ (-(4/5:ℝ)) * B := by
  have hδ : 0 ≤ curlShift α := by unfold curlShift; split <;> norm_num
  have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hmw hδ) (Real.sqrt_nonneg J)
  have h₂ := normal_curl_price_minimum hm (hmw.trans hw) hj (curlShift_le α) hW
    ((mul_le_mul_of_nonneg_right h₁ hW).trans h)
  rwa [show -((3:ℝ)/10)-1/2 = -(4/5:ℝ) by norm_num] at h₂

#print axioms curl_row_at
#print axioms curl_price_at
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

