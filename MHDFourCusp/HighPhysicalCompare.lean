import MHDFourCusp.HighPhysicalSignal

/-!
# Comparing the augmented jets

Form the pressure signal only after the time derivatives have been
recovered. Centering removes the zeroth order exactly. At every
positive order a single factor j/(r ε) converts the difference.
In particular this loss of 207 powers is paid once for the whole
word, independently of its length.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open Regional
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

variable {n : ℕ} {M A C : ℝ}
variable {I : Type} {c : I → Sample i ρ L B}

theorem gain_factor (c : Sample i ρ L B) (hq : 320+206*n ≤ c.q) :
    c.J c.p / (radius c.ε*c.ε) * c.ε^c.q ≤ price i ρ * error n c.ε := by
  have hp := c.pos
  have hr : 0 < radius c.ε := pow_pos hp _
  have hj : c.J c.p ≤ price i ρ := by rw [Sample.J,c.proj]; exact c.J_bounds.2
  have he : c.ε^c.q ≤ (radius c.ε*c.ε) * error n c.ε := by
    rw [radius,error,← pow_succ,← pow_add]
    exact pow_le_pow_of_le_one hp.le c.small (by omega)
  refine (mul_le_mul_of_nonneg_left he (div_pos c.J_pos (mul_pos hr hp)).le).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (mul_pos hr hp).ne']
  exact mul_le_mul_of_nonneg_right hj (pow_pos hp _).le

theorem signal_error (c : Sample i ρ L B) (hq : 320+206*n ≤ c.q) (α : Word)
    (hC : 0 ≤ C) (h : ‖jet α (leftField c) 0 - jet α (rightField c) 0‖ ≤ C * |c.ε^c.q|) :
    ‖jet α (signalAct c) 0 - jet α (signalRef c) 0‖ ≤ C * price i ρ * error n c.ε := by
  have he : 0 < error n c.ε := pow_pos c.pos _
  have hp : 0 ≤ price i ρ := zero_le_one.trans (price_one i ρ)
  by_cases hα : 0 < α.length
  · have hu : ContDiffAt ℝ ∞ c.u.sol c.z := c.close.smooth
    have hr : 0 < radius c.ε := pow_pos c.pos _
    rw [signalAct,signalRef,jet_signal hu _ _ _ hα,jet_signal c.plane.1 _ _ _ hα,
      mul_smul,mul_smul,← jet_physical hu,← jet_physical c.plane.1,
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos c.J_pos (mul_pos hr c.pos))]
    rw [abs_of_pos (pow_pos c.pos _)] at h
    refine (mul_le_mul_of_nonneg_left h (div_pos c.J_pos (mul_pos hr c.pos)).le).trans ?_
    rw [mul_left_comm,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (gain_factor c hq) hC
  · have ha : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    have h₀ : signalAct c 0 - signalRef c 0 = 0 := by simp [signalAct,signalRef,signal,physical]
    change ‖signalAct c 0 - signalRef c 0‖ ≤ _
    rw [h₀,norm_zero]
    exact mul_nonneg (mul_nonneg hC hp) he.le

theorem signal_comparison (hA : 0 ≤ A) (h : ∀ k, RawBound n M (c k))
    (h₁ : ∀ k j, ‖step j (signalRef (c k)) 0‖ ≤ A)
    (hq : ∀ k, 320+206*n ≤ (c k).q)
    (hjet : Compared (fun k => (c k).ε^(c k).q) n (n+1)
      (fun k => leftField (c k)) (fun k => rightField (c k))) :
    Compared (fun k => error n (c k).ε) n (n+1)
      (fun k => signalAct (c k)) (fun k => signalRef (c k)) := by
  refine ⟨fun k => signal_smooth (c k).close.smooth _ _ _,
    fun k => signal_smooth (c k).plane.1 _ _ _,?_⟩
  intro α hα hm
  obtain ⟨C,hC,hb⟩ := hjet.bound α hα hm
  have hd := mul_nonneg hC (zero_le_one.trans (price_one i ρ))
  have hs := hA.trans (le_max_left A (price i ρ * M))
  refine ⟨C * price i ρ + max A (price i ρ * M),add_nonneg hd hs,?_⟩
  intro k
  have he := signal_error (c k) (hq k) α hC (hb k).2.2
  have hv := reference_signal (c k) hA (h k) (h₁ k) α hα
  refine ⟨hv.trans (le_add_of_nonneg_left hd),fun _ => ?_,?_⟩
  · have ht := norm_add_le (jet α (signalAct (c k)) 0 - jet α (signalRef (c k)) 0)
      (jet α (signalRef (c k)) 0)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (he.trans (mul_le_of_le_one_right hd
      (pow_le_one₀ (c k).pos.le (c k).small))) hv)
  · exact he.trans (mul_le_mul (le_add_of_nonneg_right hs) (le_abs_self _)
      (pow_pos (c k).pos _).le (add_nonneg hd hs))

theorem augmented_comparison (hA : 0 ≤ A) (h : ∀ k, RawBound n M (c k))
    (h₁ : ∀ k j, ‖step j (signalRef (c k)) 0‖ ≤ A)
    (hq : ∀ k, 320+206*n ≤ (c k).q)
    (hjet : Compared (fun k => (c k).ε^(c k).q) n (n+1)
      (fun k => leftField (c k)) (fun k => rightField (c k))) :
    Cusp.Entry.Jet Cartesian.e none (fun _ => 0) (fun _ => 0)
      (fun k => error n (c k).ε) (n+1) 0 (n+1) (n+1)
      (fun k => actual (c k)) (fun k => plane (c k)) := by
  have hweak : Compared (fun k => error n (c k).ε) n (n+1)
      (fun k => leftField (c k)) (fun k => rightField (c k)) := by
    refine ⟨hjet.left,hjet.right,?_⟩
    intro α hα hm
    obtain ⟨C,hC,hb⟩ := hjet.bound α hα hm
    refine ⟨C,hC,fun k => ⟨(hb k).1,(hb k).2.1,
      (hb k).2.2.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩⟩
    change |(c k).ε^(c k).q| ≤ |error n (c k).ε|
    rw [abs_of_pos (pow_pos (c k).pos _)]
    have hk := hq k
    exact (pow_le_pow_of_le_one (c k).pos.le (c k).small
      (show 113+206*n ≤ (c k).q by omega)).trans (le_abs_self _)
  exact hweak.prod (signal_comparison hA h h₁ hq hjet)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
