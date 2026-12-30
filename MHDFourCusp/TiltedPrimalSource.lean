import MHDFourCusp.EntranceMixedClockHits
import MHDFourCusp.TiltedPrimalTrace

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Divergence (dt)
open Commutator (splits)
open scoped ContDiff

/-- The physical value and position have a tested source on the actual
fixed cut. All coefficient hits are at most the original weight. The
undifferentiated value source is kept as a separate bounded forcing. -/
theorem entrance_primal_source_weak
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m Γ B : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (hJ₀ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ₁ : q.J (affineClock t d₀ g x) ≤ 1)
    (hn : α.length ≤ N) (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hv : q.Valid (affineClock t d₀ g x))
    (hc : ContinuousAt (affineClock t d₀ g) x)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0)
    (hgs : ContDiffAt ℝ ∞ g x)
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hΓg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γ)
    (hRB : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (affineClock t d₀ g x)) *
        ‖jet β (nativeRhs q ∘ affineClock t d₀ g) x‖) ≤ B)
    (hα : 0 < α.length) :
    let F := affineClock t d₀ g
    let R := nativeRhs q ∘ F
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖step none (jet α (nativeValue q ∘ F)) x‖) ≤
      |g x| * B + (2:ℝ)^N * (Γ * (B + ‖R x‖)) := by
  intro F R
  let J := q.J (F x)
  let r := Real.sqrt J
  let w := m ^ power α
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hwr : 0 ≤ w*r := mul_nonneg hw hr
  have hw₁ : w ≤ 1 := by
    rw [← Real.rpow_zero m]; exact Real.rpow_le_rpow_of_exponent_ge hm hm₁ (power_nonneg α)
  have hr₁ : r ≤ 1 := Real.sqrt_le_one.mpr hJ₁
  have htime := (actual_affine_clock_value_germs q t d₀ g x 0 ht hy hc hv hg).1
  have hword : step none (jet α (nativeValue q ∘ F)) x =
      g x • jet α R x + lowerClock g α R x := by
    rw [← commute hP α none]
    change jet α (D dt (nativeValue q ∘ F)) x = _
    rw [(jet_congr htime α).self_of_nhds]
    exact clockScalar_word g R α hgs hR
  let T := fun (a : Word × Word) => jet a.1 (clockScalar (F := State × ℝ) g) x (jet a.2 R x)
  have hterm (b : Word × Word) (hb : b ∈ splits 1 α) :
      (w*r) * ‖T b‖ ≤ Γ*(B+‖R x‖) := by
    obtain ⟨β,γ⟩ := b
    have hlen := Commutator.order_of_split hb
    have hlow : w * (r * ‖jet γ R x‖) ≤ B + ‖R x‖ := by
      by_cases hγ : γ = []
      · subst γ
        change w * (r * ‖R x‖) ≤ _
        exact ((mul_le_of_le_one_left (mul_nonneg hr (norm_nonneg _)) hw₁).trans
          (mul_le_of_le_one_left (norm_nonneg _) hr₁)).trans (le_add_of_nonneg_left hB)
      · have hp : power γ ≤ power α :=
          power_mono (by linarith only [split_degree hb,degree_pos β])
        exact (weaken hm hm₁ hp (mul_nonneg hr (norm_nonneg _))
          (hRB _ (List.length_pos_iff.mpr hγ) (by omega))).trans
          (le_add_of_nonneg_right (norm_nonneg _))
    have hT : ‖T (β,γ)‖ ≤ Γ * ‖jet γ R x‖ :=
      ((jet β (clockScalar (F := State × ℝ) g) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hΓg β (by omega) (by omega)) (norm_nonneg _))
    calc
      _ ≤ (w*r) * (Γ*‖jet γ R x‖) := mul_le_mul_of_nonneg_left hT hwr
      _ = Γ*(w*(r*‖jet γ R x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hΓ
  have hsum := sum_le (splits 1 α) T hwr hterm
  have hs : ((splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hn)
  rw [hword]
  change w * (r * ‖g x • jet α R x + lowerClock g α R x‖) ≤ _
  calc
    _ ≤ w * (r * (‖g x • jet α R x‖ + ‖lowerClock g α R x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr) hw
    _ = |g x| * (w * (r * ‖jet α R x‖)) + (w*r) * ‖lowerClock g α R x‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hRB _ hα hn) (abs_nonneg _))
      (hsum.trans (mul_le_mul_of_nonneg_right hs (mul_nonneg hΓ (add_nonneg hB (norm_nonneg _)))))

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_primal_source_weak
