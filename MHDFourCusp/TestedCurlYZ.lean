import MHDFourCusp.TiltedTestedCurlBridge
import MHDFourCusp.TiltedCurlScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

theorem scaled_word_Y_Z_test_bounds (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε P : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (ha : 0 < α.length) (hN : α.length ≤ N)
    (hc : SmallChange.Bounds q (F x) ε P) :
    let c := Top.c q (F x)
    let u := StripNorm.column (pulledStateJet q F α x)
    let S := pulledScaledSize q F ε N m x
    let r := m ^ power α * Real.sqrt (q.J (F x))
    (∀ i, r * ‖c.Y u i‖ ≤ 2*P*S) ∧
      r * ‖c.Z u‖ ≤ 5*P^2*S := by
  let w := pulledStateJet q F α x
  let z := SmallDensity.scaled ε w
  let u := StripNorm.column w
  let c := Top.c q (F x)
  let S := pulledScaledSize q F ε N m x
  let a := m ^ power α
  let b := Real.sqrt (q.J (F x))
  let r := a*b
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos hm _).le
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : b ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hJ1
  have hr : 0 ≤ r := mul_nonneg ha0 hb0
  have hp : 0 ≤ P := zero_le_one.trans hc.one
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨hgeom,hstate⟩ := pulled_scaled_geometry_and_state q F ε x hm hJ hJ1 ha hN
  change a * ‖z - Frame.πH (Fin 2) State z‖ ≤ S at hgeom
  change a * (b * ‖z‖) ≤ S at hstate
  have hstate' : r * ‖z‖ ≤ S := by calc
    _ = a * (b * ‖z‖) := by dsimp [r]; ring
    _ ≤ _ := hstate
  have hv : r * ‖u.v‖ ≤ S := by
    apply (mul_le_mul_of_nonneg_left ?_ hr).trans hstate'
    exact (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hw (i : Fin 2) : r * ‖u.w i‖ ≤ S := by
    apply (mul_le_mul_of_nonneg_left ?_ hr).trans hstate'
    exact (norm_le_pi_norm z.2.2.2 i).trans ((norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z)))
  have hk (i : Fin 2) : a * (ε * |u.k i|) ≤ S := by
    apply (mul_le_mul_of_nonneg_left ?_ ha0).trans hgeom
    rw [Frame.complement]
    have hx : ‖z.2.1.2 i‖ ≤ ‖(z.1, z.2.1, (0 : State × (Fin 2 → State)))‖ :=
      (norm_le_pi_norm z.2.1.2 i).trans ((norm_snd_le z.2.1).trans
        ((norm_fst_le (z.2.1,(0 : State × (Fin 2 → State)))).trans
         (norm_snd_le (z.1,(z.2.1,(0 : State × (Fin 2 → State)))))))
    change ‖ε • u.k i‖ ≤ _ at hx
    rwa [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg he] at hx
  have hV : ‖c.V‖ ≤ P*ε := hc.V.trans (mul_le_mul_of_nonneg_left
    (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right he1 he) hp)
  have hK (i) : r * ‖u.k i • c.V‖ ≤ P*S := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ r * (|u.k i| * (P*ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (abs_nonneg _)) hr
      _ = b * (P * (a * (ε*|u.k i|))) := by dsimp [r]; ring
      _ ≤ 1 * (P*S) :=
        mul_le_mul hb1 (mul_le_mul_of_nonneg_left (hk i) hp) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hY (i) : r * ‖c.Y u i‖ ≤ 2*P*S := by
    change r * ‖u.w i - u.k i • c.V‖ ≤ _
    have hps : S ≤ P*S := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.one hS
    calc
      _ ≤ r * (‖u.w i‖ + ‖u.k i • c.V‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr
      _ = r * ‖u.w i‖ + r * ‖u.k i • c.V‖ := mul_add _ _ _
      _ ≤ P*S + P*S := add_le_add ((hw i).trans hps) (hK i)
      _ = _ := by ring
  have hM : r * ‖c.M u.v‖ ≤ P*S := by
    calc
      _ ≤ r * (P*‖u.v‖) := mul_le_mul_of_nonneg_left
        ((c.M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc.M (norm_nonneg _))) hr
      _ = P * (r * ‖u.v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hp
  have hC (i) : r * ‖c.C i (c.Y u i)‖ ≤ 2*P^2*S := by
    calc
      _ ≤ r * (P*‖c.Y u i‖) := mul_le_mul_of_nonneg_left
        (((c.C i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hc.C i) (norm_nonneg _))) hr
      _ = P * (r * ‖c.Y u i‖) := by ring
      _ ≤ P * (2*P*S) := mul_le_mul_of_nonneg_left (hY i) hp
      _ = _ := by ring
  refine ⟨hY,?_⟩
  change r * ‖c.M u.v + ∑ i, c.C i (c.Y u i)‖ ≤ _
  rw [Fin.sum_univ_two]
  have hPP : P*S ≤ P^2*S := by
    calc
      _ = (P*1)*S := by ring
      _ ≤ (P*P)*S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.one hp) hS
      _ = _ := by ring
  calc
    _ ≤ r*(‖c.M u.v‖ + (‖c.C 0 (c.Y u 0)‖ + ‖c.C 1 (c.Y u 1)‖)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)) hr
    _ = r*‖c.M u.v‖ + (r*‖c.C 0 (c.Y u 0)‖ + r*‖c.C 1 (c.Y u 1)‖) := by ring
    _ ≤ P^2*S + (2*P^2*S + 2*P^2*S) := add_le_add (hM.trans hPP) (add_le_add (hC 0) (hC 1))
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
