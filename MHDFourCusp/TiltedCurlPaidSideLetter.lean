import MHDFourCusp.TiltedCurlPaidSmooth

/-!
# Projecting the time letter of a transverse curl

The two projections use different physical units. A slope is taken
from the strong geometric component with weight ε, while a side state
is taken from the weak component with weight √J. Apply the projection
to the time word itself so no extra inverse spacing is introduced.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

def curlSideK (i : Axis) : Q →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i : PressureRows.Slopes →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ PressureRows.Slopes)).comp (Frame.G (Fin 2) State)

def curlSideW (i : Axis) : Q →L[ℝ] State :=
  ((ContinuousLinearMap.proj i : (Axis → State) →L[ℝ] State).comp
    (ContinuousLinearMap.snd ℝ State (Axis → State))).comp (Frame.H (Fin 2) State)

private theorem scalar_hit_norm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (l : Point → ℝ) {x : Point} (hl : ContDiffAt ℝ ∞ l x) (β : Word) (y : Y) :
    ‖jet β (clockScalar (F := Y) l) x y‖ = |jet β l x| * ‖y‖ := by
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Y)
  have he : jet β (clockScalar (F := Y) l) x = jet β l x • ContinuousLinearMap.id ℝ Y :=
    jet_linear hl M β
  rw [he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    norm_smul,Real.norm_eq_abs]

/-- One bound for either of the two projections. -/
private theorem side_clock_hit {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Q →L[ℝ] Y) (l : Point → ℝ) (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ r : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hl : ContDiffAt ℝ ∞ l x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N → |jet β l x| ≤ Γ)
    (hproj : ∀ γ : Word, 0 < γ.length → γ.length ≤ N →
      m ^ power γ * (r * ‖P (pulledStateJet q F γ x)‖) ≤ pulledScaledSize q F ε N m x) :
    m ^ (power α + 3/10) *
      (r * ‖lowerClock l α (step none (P ∘ (state q ∘ F))) x‖) ≤
      (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x) := by
  let w := m ^ (power α + 3/10)
  let S := pulledScaledSize q F ε N m x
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
    rw [scalar_hit_norm l hl]
    calc
      _ = |jet β l x| * (w * (r * ‖jet γ R x‖)) := by ring
      _ ≤ _ := mul_le_mul (hclock β hh.1 (by omega)) hd
        (mul_nonneg hw (mul_nonneg hr (norm_nonneg _))) hΓ
  have hsum := Recovery.Product.sum_le (Commutator.splits 1 α) T (mul_nonneg hw hr) hterm
  have hc : ((Commutator.splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
  rw [mul_assoc] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ hS))

theorem side_clock_projections (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ : ℝ) (l : Point → ℝ) (j : Axis)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hl : ContDiffAt ℝ ∞ l x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N → |jet β l x| ≤ Γ) :
    let u := m ^ (power α + 3/10)
    let T := (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)
    u * (ε * |lowerClock l α (step none (q.K j ∘ F)) x|) ≤ T ∧
    u * (Real.sqrt (q.J (F x)) * ‖lowerClock l α (step none (q.W j ∘ F)) x‖) ≤ T := by
  intro u T
  have hp (γ : Word) (hγ : 0 < γ.length) (hn : γ.length ≤ N) :=
    pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmJ) hJ1 hγ hn
  constructor
  · rw [← Real.norm_eq_abs]
    refine side_clock_hit (curlSideK j) l q F x α N m ε Γ ε hm (hmJ.trans hJ1)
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
  · refine side_clock_hit (curlSideW j) l q F x α N m ε Γ (Real.sqrt (q.J (F x)))
      hm (hmJ.trans hJ1) (Real.sqrt_nonneg _) hΓ hα hf hl hclock ?_
    intro γ hγ hn
    let w := pulledStateJet q F γ x
    let z := SmallDensity.scaled ε w
    have h : ‖curlSideW j w‖ ≤ ‖z‖ :=
      (norm_le_pi_norm z.2.2.2 j).trans
        ((norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z)))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hm.le _)).trans (hp γ hγ hn).2

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
