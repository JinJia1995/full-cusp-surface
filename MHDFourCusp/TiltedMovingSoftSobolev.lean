import MHDFourCusp.TiltedMovingSoftOrder
import MHDFourCusp.TiltedMaterialShrinkWindow

/-!
# Removing half a power of physical spacing

We apply the existing shrinking-cell Sobolev theorem to a constant
multiple of the same scaling map on each slice. The mass bound uses
the real minimum m and the derivative weight uses b. No bound b ≤ J
is needed. The second lemma includes a time derivative and the two
spatial derivatives required by Sobolev.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory MaterialShrink
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq κ]

def ScaleMass (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (v : D) (f : D → F) (S : F →L[ℝ] F) (m w E : ℝ) (N : ℕ) : Prop :=
  ∃ d : Icc a b → ℝ, Integrable d (cellVolume a b) ∧
    (∫ z, d z ∂cellVolume a b) ≤ E ∧
    ∀ α : List κ, 0 < α.length → α.length ≤ N → ∀ z : Icc a b,
      w^(2*MaterialShrink.power t α) * (m * ‖S (Cusp.Chain.mixed e α f (v + L z.val))‖^2) ≤ d z

theorem scale_sobolev [Fintype κ] [CompleteSpace F] (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : Strip.Point 2), Icc a b ⊆ Icc A B →
      (∀ i, a i < b i) → ∀ (v : D) (f : D → F) (S : F →L[ℝ] F) (m w E : ℝ) (N : ℕ),
      0 < m → 0 < w → w ≤ 1 →
      (∃ g : D → F, ContDiff ℝ ∞ g ∧ ∀ y : Icc a b, g =ᶠ[𝓝 (v + L y.val)] f) →
      ScaleMass a b L e t v f S m w E N →
      ∀ (β : List κ), 0 < β.length → β.length+2 ≤ N → ∀ z : Icc a b,
      Real.sqrt m * (w ^ afterSobolev t β * ‖S (Cusp.Chain.mixed e β f (v + L z.val))‖) ≤
        C * Real.sqrt E / Real.sqrt ((cellVolume a b).real univ) := by
  obtain ⟨C,hC,sob⟩ := jet_sobolev (F := F) A B L e t p hspace hL
  refine ⟨C,hC,?_⟩
  rintro a b sub ab v f S m w E N hm hw hw₁ hg ⟨d,I,H,bound⟩ β hβ hN z
  let R := Real.sqrt (m/w)
  let T := R • S
  have Rpos : 0 ≤ R := Real.sqrt_nonneg _
  have ratio : w * R^2 = m := by
    rw [show R^2 = m/w from Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hw.ne'
  have norm (u : F) : ‖T u‖ = R * ‖S u‖ := by
    change ‖R • S u‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg Rpos]
  have mass : Mass a b L e t v f T w E N := by
    refine ⟨d,I,H,?_⟩
    intro α ha hn y
    rw [norm,mul_pow,← mul_assoc w,ratio]
    exact bound α ha hn y
  have h := sob a b sub ab v f T w E N hw hw₁ hg mass β hβ hN z
  have rr : Real.sqrt w * R = Real.sqrt m := by
    unfold R
    rw [← Real.sqrt_mul hw.le,mul_div_cancel₀ _ hw.ne']
  rw [norm,mul_left_comm (w ^ _),← mul_assoc,rr] at h
  exact h

variable {n N : ℕ} {r m : ℝ}

theorem reserve_step (t : κ) (β : List κ) (hlen : β.length+3 ≤ n+1) (hn : 0 < n)
    (hN : n+1 ≤ N) :
    afterSobolev t (β++[t]) ≤ MaterialShrink.low t β ∧
    level N (n+1) * afterSobolev t (β++[t]) ≤ level N n * MaterialShrink.low t β := by
  have hc : (β.count t:ℝ) ≤ β.length := by exact_mod_cast List.count_le_length
  have hlen' : (β.length:ℝ)+3 ≤ n+1 := by exact_mod_cast hlen
  have dn : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha := (level_mem hn (by omega : n ≤ N)).1
  have hb := (level_mem (by omega : 0 < n+1) hN).1
  have diff := sub_nonneg.mpr (level_mono hn hN)
  have adj := level_adjacent hn hN
  have reserve : afterSobolev t (β++[t]) =
      max 0 (Weights.degree β.length (β.count t) - 81/5) := by
    norm_num [afterSobolev,Weights.b,Weights.s₀,Weights.sob,Weights.degree,List.count_append]
    congr 1
    ring
  let d := Weights.degree β.length (β.count t)
  have cap : d ≤ 6/5 * n := by
    unfold d Weights.degree
    linarith only [hc,hlen']
  rw [reserve]
  change max 0 (d - 81/5) ≤ max 0 (d - 12) ∧
    level N (n+1) * max 0 (d - 81/5) ≤ level N n * max 0 (d - 12)
  refine ⟨max_le_max le_rfl (by linarith only),?_⟩
  rw [mul_max_of_nonneg _ _ hb.le,mul_zero]
  refine max_le (mul_nonneg ha.le (le_max_left _ _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le)
  linarith only [mul_le_mul_of_nonneg_left cap diff,adj,diff,ha]

theorem low_transfer (t : κ) (β : List κ) (hlen : β.length+3 ≤ n+1) (hn : 0 < n)
    (hN : n+1 ≤ N) (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1) :
    (base (level N n) r m) ^ MaterialShrink.low t β ≤
      (base (level N (n+1)) r m) ^ afterSobolev t (β++[t]) := by
  have hp := hm.trans_le hr
  obtain ⟨hu,hv⟩ := reserve_step t β hlen hn hN
  rw [power_base _ _ hp hm,power_base _ _ hp hm]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hp hr₁ hu)
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hm).mpr hr) ?_)
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hp.le _)
  rw [neg_mul,neg_mul]
  exact neg_le_neg hv

#print axioms scale_sobolev
#print axioms reserve_step
#print axioms low_transfer
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

