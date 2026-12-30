import MHDFourCusp.TiltedRawClockInput
import MHDFourCusp.TiltedPrimalPowerDrift

/-! The change in the exact raw rate input is paid by second pulled
words and the change in the two known clock slopes. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (D Axis db dy Chart)
open Divergence (dt)

private theorem adjusted_slot_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a a₀ δ G H B : ℝ} {v v₀ w w₀ : V}
    (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hv : ‖v-v₀‖ ≤ δ) (hw : ‖w-w₀‖ ≤ δ) (hw₀ : ‖w₀‖ ≤ B)
    (ha : |a| ≤ G) (hda : |a-a₀| ≤ H) :
    ‖(v-a • w)-(v₀-a₀ • w₀)‖ ≤ (1+G)*δ+H*B := by
  have e : (v-a • w)-(v₀-a₀ • w₀) =
      (v-v₀) - (a • (w-w₀)+(a-a₀) • w₀) := by
    rw [smul_sub,sub_smul]
    abel
  have hsum : ‖a • (w-w₀)+(a-a₀) • w₀‖ ≤ G*δ+H*B := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul ha hw (norm_nonneg _) hG)
      (mul_le_mul hda hw₀ (norm_nonneg _) hH)
  rw [e]
  exact ((norm_sub_le _ _).trans (add_le_add hv hsum)).trans_eq (by ring)

/-- The l-infinity norm on the finite product does not introduce a
number-of-components factor. Pay only for the two clock slopes. -/
theorem pulled_raw_input_increment (q : Chart) (ε : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x x₀ : Point)
    (δ G H B : ℝ) (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hu : ∀ β : Word, β.length ≤ 2 →
      ‖jet β (q.U ∘ affineClock t d₀ g) x-jet β (q.U ∘ affineClock t d₀ g) x₀‖ ≤ δ)
    (hX : ∀ β : Word, β.length ≤ 2 →
      ‖jet β (q.Φ ∘ affineClock t d₀ g) x-jet β (q.Φ ∘ affineClock t d₀ g) x₀‖ ≤ δ)
    (hbu : ∀ β ∈ ([[none],[some 0,none]] : List Word),
      ‖jet β (q.U ∘ affineClock t d₀ g) x₀‖ ≤ B)
    (hbX : ∀ β ∈ ([[none],[some 0,none]] : List Word),
      ‖jet β (q.Φ ∘ affineClock t d₀ g) x₀‖ ≤ B)
    (hs : ∀ i : Axis, |rawClockSlope t g x i| ≤ G)
    (hd : ∀ i : Axis, |rawClockSlope t g x i-rawClockSlope t g x₀ i| ≤ H) :
    ‖pulledRawRateInput q ε t d₀ g x-pulledRawRateInput q ε t d₀ g x₀‖ ≤
      (1+G)*δ+H*B := by
  let F := affineClock t d₀ g
  let U := q.U ∘ F
  let X := q.Φ ∘ F
  let k := rawClockSlope t g x
  let k₀ := rawClockSlope t g x₀
  let L := (1+G)*δ+H*B
  have hL₀ : 0 ≤ L := by positivity
  have hδL : δ ≤ L := by
    dsimp only [L]
    nlinarith only [mul_nonneg hG hδ,mul_nonneg hH hB]
  have u (i : Axis) : ‖(D (dy i) U x-k i • D dt U x)-
      (D (dy i) U x₀-k₀ i • D dt U x₀)‖ ≤ L :=
    adjusted_slot_le hG hH (hu [some i.succ] (by simp)) (hu [none] (by simp))
      (hbu [none] (by simp)) (hs i) (hd i)
  have p (i : Axis) : ‖(D (dy i) X x-k i • D dt X x)-
      (D (dy i) X x₀-k₀ i • D dt X x₀)‖ ≤ L :=
    adjusted_slot_le hG hH (hX [some i.succ] (by simp)) (hX [none] (by simp))
      (hbX [none] (by simp)) (hs i) (hd i)
  have u₂ (i : Axis) : ‖(D (dy i) (D db U) x-k i • D dt (D db U) x)-
      (D (dy i) (D db U) x₀-k₀ i • D dt (D db U) x₀)‖ ≤ L :=
    adjusted_slot_le hG hH (hu [some 0,some i.succ] (by simp)) (hu [some 0,none] (by simp))
      (hbu [some 0,none] (by simp)) (hs i) (hd i)
  have p₂ (i : Axis) : ‖(D (dy i) (D db X) x-k i • D dt (D db X) x)-
      (D (dy i) (D db X) x₀-k₀ i • D dt (D db X) x₀)‖ ≤ L :=
    adjusted_slot_le hG hH (hX [some 0,some i.succ] (by simp)) (hX [some 0,none] (by simp))
      (hbX [some 0,none] (by simp)) (hs i) (hd i)
  unfold pulledRawRateInput
  dsimp only
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_le_iff,
    pi_norm_le_iff_of_nonneg hL₀,Pi.sub_apply]
  refine ⟨hL₀,⟨⟨(hu [] (by simp)).trans hδL,?_⟩,(hX [some 0] (by simp)).trans hδL,?_⟩,
    ⟨⟨(hu [some 0] (by simp)).trans hδL,?_⟩,(hX [some 0,some 0] (by simp)).trans hδL,?_⟩,
    (hu [some 0,some 0] (by simp)).trans hδL⟩
  · exact (pi_norm_le_iff_of_nonneg hL₀).mpr p
  · exact (pi_norm_le_iff_of_nonneg hL₀).mpr u
  · exact (pi_norm_le_iff_of_nonneg hL₀).mpr p₂
  · exact (pi_norm_le_iff_of_nonneg hL₀).mpr u₂

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.pulled_raw_input_increment
