import MHDFourCusp.TiltedCurlPaidIdentity

/-!
# Restoring one time letter in the spacing equation

A nonempty clock hit removes at least one letter. Restoring the time
letter keeps the order at most N and increases the exponent by at most
3/10. Through order sixteen the restored exponent is zero. The same
is true whenever the degree stays below the onset of the time weight.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

def curlShift (α : Word) : ℝ :=
  if α.length ≤ 16 ∨ degree α ≤ 189/10 then 0 else 3/10

theorem curlShift_le (α : Word) : curlShift α ≤ 3/10 := by
  unfold curlShift
  split <;> norm_num

theorem curlShift_low (α : Word) (h : α.length ≤ 16) : curlShift α = 0 :=
  if_pos (Or.inl h)

theorem curl_restore_power {α β γ : Word}
    (h : (β,γ) ∈ Commutator.splits 1 α) :
    power (none :: γ) ≤ power α + curlShift α := by
  obtain ⟨hb,hdeg⟩ := Commutator.order_of_split h
  have hn : β ≠ [] := List.length_pos_iff.mp hb
  unfold curlShift
  split
  · rename_i hzero
    have hd : degree (none :: γ) ≤ 96/5 := by
      rcases hzero with hlen | hlow
      · have hlen' : ((none :: γ).length : ℝ) ≤ 16 := by
          exact_mod_cast (show (none :: γ).length ≤ 16 by simp only [List.length_cons]; omega)
        linarith only [degree_hi (none :: γ), hlen']
      · have hb' : (1 : ℝ) ≤ β.length := by exact_mod_cast hb
        rw [cons_degree, if_pos rfl]
        linarith only [hlow, hb', degree_lo β, split_degree h]
    rw [Recovery.Product.power_eq (none :: γ), max_eq_left (sub_nonpos.mpr hd), add_zero]
    exact power_nonneg _
  · exact clock_curl_power h hn

/-- All the clock derivatives in this quantity depend only on the
chosen lapse and time coordinate. It is finite even for N = 0. -/
def normalClockSize (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (N : ℕ) (x : Point) :=
  ∑ i : Axis, ∑ β ∈ Hierarchy.positive N, |jet β (entranceClockSlope t g i) x|

theorem normalClockSize_nonneg (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (N : ℕ) (x : Point) :
    0 ≤ normalClockSize t g N x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem clock_letter_bound (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (N : ℕ)
    (x : Point) (i : Axis) (β : Word) (hb : 0 < β.length) (hN : β.length ≤ N) :
    |jet β (entranceClockSlope t g i) x| ≤ normalClockSize t g N x := by
  have hβ := positive_mem hb hN
  exact (Finset.single_le_sum
    (f := fun b => |jet b (entranceClockSlope t g i) x|) (fun _ _ => abs_nonneg _) hβ).trans
    (Finset.single_le_sum
      (f := fun j => ∑ b ∈ Hierarchy.positive N, |jet b (entranceClockSlope t g j) x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

private theorem clock_scalar_apply (l : Point → ℝ) {x : Point}
    (hl : ContDiffAt ℝ ∞ l x) (β : Word) (u : ℝ) :
    jet β (clockScalar (F := ℝ) l) x u = jet β l x * u := by
  let P := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have he : jet β (clockScalar (F := ℝ) l) x = P (jet β l x) := jet_linear hl P β
  rw [he]
  rfl

private theorem spacing_hit (q : Chart) (F : Point → Point) (x : Point)
    (γ : Word) (N : ℕ) (m ε : ℝ) (hm : 0 < m) (he : 0 ≤ ε)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hf : ContDiffAt ℝ ∞ (state q ∘ F) x) (hn : (none :: γ).length ≤ N) :
    m ^ power (none :: γ) * (ε * |jet γ (step none (q.J ∘ F)) x|) ≤
      pulledScaledSize q F ε N m x := by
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
    (pulled_scaled_geometry_and_state q F ε x hm hJ hJ1 (by simp) hn).1

theorem normal_clock_weight (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ : ℝ) (l : Point → ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hl : ContDiffAt ℝ ∞ l x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N → |jet β l x| ≤ Γ) :
    m ^ (power α + curlShift α) * (ε * |lowerClock l α (step none (q.J ∘ F)) x|) ≤
      (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x) := by
  let w := m ^ (power α + curlShift α)
  let S := pulledScaledSize q F ε N m x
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
      Real.rpow_le_rpow_of_exponent_ge hm (hmJ.trans hJ1) (curl_restore_power ha)
    let y := jet γ (step none (q.J ∘ F)) x
    have hd : w * (ε * |y|) ≤ S :=
      (mul_le_mul_of_nonneg_right hp (mul_nonneg he (abs_nonneg y))).trans
        (spacing_hit q F x γ N m ε hm he (hm.le.trans hmJ) hJ1 hf hn)
    change w * ε * ‖jet β (clockScalar (F := ℝ) l) x y‖ ≤ _
    rw [clock_scalar_apply l hl, Real.norm_eq_abs, abs_mul]
    calc
      _ = |jet β l x| * (w * (ε * |y|)) := by ring
      _ ≤ _ := mul_le_mul (hclock β hlength.1 (by omega)) hd
        (mul_nonneg hw (mul_nonneg he (abs_nonneg y))) hΓ
  have hsum := Recovery.Product.sum_le (Commutator.splits 1 α) T (mul_nonneg hw he) hterm
  have hc : ((Commutator.splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
  rw [mul_assoc, Real.norm_eq_abs] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ hS))

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
