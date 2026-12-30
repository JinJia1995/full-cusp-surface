import MHDFourCusp.TiltedMovingSoftWindow

/-!
# A uniform low-order bound in the new weights

The threshold varies with the parent box, lower bound for cell size
and energy. The bound itself depends only on the original normalized
jets through order thirteen and stays independent of both orders.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory MaterialShrink
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq κ] [Fintype κ] [CompleteSpace F]

theorem next_window (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (E H c₀ Δ P B₀ : ℝ) (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hd : 0 < Δ) (hp : 0 < P) (hB : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ a b : Strip.Point 2, Icc a b ⊆ Icc A B → (∀ i, a i < b i) →
      Δ*ε^2 ≤ b 0 - a 0 → P ≤ (b 1 - a 1) * (b 2 - a 2) →
    ∀ (s₀ s₁ c : ℝ) (m : ℝ → ℝ) (n N : ℕ) (f : D → F) (S T : F →L[ℝ] F),
      ε ≤ 1 → c₀*ε ≤ c → 5 ≤ n → n+1 ≤ N → m s₀ ≤ H*ε^50 → Time.Clock m s₀ s₁ c →
      (∀ w, ε * ‖w‖ ≤ ‖S w‖) → (∀ w, ε * ‖T w‖ ≤ ‖w‖) →
      (∀ s ∈ Icc s₀ s₁, ∃ g : D → F, ContDiff ℝ ∞ g ∧
        ∀ y : Icc a b, g =ᶠ[𝓝 (s • e t + L y.val)] f) →
      (∀ s ∈ Icc s₀ s₁, ScaleMass a b L e t (s • e t) f S (m s)
        (base (level N (n+1)) (m s₀) (m s)) E (n+1)) →
      (∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖T (Cusp.Chain.mixed e β f (s₀ • e t + L y.val))‖ ≤ B₀) →
      ∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b, ∀ β : List κ,
        2*β.length ≤ n+2 →
        base (level N n) (m s₀) (m s) ^ MaterialShrink.low t β *
          ‖T (Cusp.Chain.mixed e β f (s • e t + L y.val))‖ ≤ B₀+1 := by
  obtain ⟨C,hC,hsob⟩ := scale_sobolev (F := F) A B L e t p hspace hL
  have hδ : 0 < Real.sqrt (Δ*P) := Real.sqrt_pos.mpr (mul_pos hd hp)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    small_scales (E := E) hC hδ hH hc₀,
    small_scales (E := E) (mul_nonneg zero_le_two hC) hδ hH hc₀] with ε hε hscale hscale'
  have he := hε.1
  intro a b sub ab hw ht s₀ s₁ c m n N f S T he₁ hc hn hN cap clock hS hT smooth mass init
  let W := Real.sqrt ((cellVolume a b).real univ)
  let K := C * Real.sqrt E / W
  have hk : 0 ≤ K := div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hw' : Real.sqrt (Δ*P)*ε ≤ W :=
    sqrt_mass_lower (fun i => (ab i).le) he.le hd.le hp.le hw ht
  have start := left_mem_Icc.mpr clock.ordered
  have hr := clock.pos _ start
  have price := (hscale W c (m s₀) hw' hc hr.le cap).1
  have initial : (m s₀)^(1/10:ℝ) * (2*K) ≤ ε*ε := by
    refine le_trans (le_of_eq ?_) (hscale' W c (m s₀) hw' hc hr.le cap).2
    unfold K
    ring
  have np : 0 < n := by omega
  have ha := level_mem np (by omega : n ≤ N)
  have hb := level_mem (by omega : 0 < n+1) hN
  have cut (u) (hu : u ∈ Icc s₀ s₁) :=
    hsob a b sub ab (u • e t) f S (m u) _ E (n+1) (clock.pos _ hu)
      (base_pos _ hr (clock.pos _ hu))
      ((upper hb.1.le (clock.pos _ hu) (Closing.fall clock hu)).trans clock.initial)
      (smooth u hu) (mass u hu)
  intro s hs y β len
  let u := Cusp.Chain.mixed e β f (s • e t + L y.val)
  let v := Cusp.Chain.mixed e β f (s₀ • e t + L y.val)
  let w := base (level N n) (m s₀) (m s)
  have wp : 0 < w := base_pos _ hr (clock.pos _ hs)
  have wr : w ≤ m s₀ := upper ha.1.le (clock.pos _ hs) (Closing.fall clock hs)
  have lpos : 0 ≤ MaterialShrink.low t β := le_max_left _ _
  have first : w ^ MaterialShrink.low t β * ‖T v‖ ≤ B₀+1/2 := by
    by_cases hl : 14 ≤ β.length
    · have hconv : (ε*ε)*‖T v‖ ≤ ‖S v‖ := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hT v) he.le).trans (hS v)
      have hit := cut s₀ start β (by omega) (by omega) y
      rw [entry _ hr] at hit
      have cv' : ε*ε*(2*‖T v‖) ≤ 2*‖S v‖ :=
        (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hconv zero_le_two)
      have hit' : Real.sqrt (m s₀) * ((m s₀)^afterSobolev t β * (2*‖S v‖)) ≤ 2*K := by
        rw [mul_left_comm ((m s₀)^_),mul_left_comm]
        exact mul_le_mul_of_nonneg_left hit zero_le_two
      have hh := high_jet_le_one hr clock.initial he (by positivity) cv'
        (low_reserve t β hl) hit' initial
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow wp.le wr lpos)
        (norm_nonneg _)).trans ?_
      linarith only [hh,hB]
    · exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one wp.le (wr.trans clock.initial) lpos)).trans
          ((init y β (by omega)).trans (le_add_of_nonneg_right (by norm_num)))
  have step : w ^ MaterialShrink.low t β * ‖T u - T v‖ ≤ ε^4 := by
    refine weighted_drift e t β (L y.val) f S T np hN (by omega) he clock hS hT ?_ hk price ?_ hs
    · intro r h
      obtain ⟨g,hg,localEq⟩ := smooth r h
      exact ⟨g,hg,localEq y⟩
    · intro r h
      exact cut r h (β++[t]) (by simp)
        (by simp only [List.length_append,List.length_singleton]; omega) y
  calc
    _ ≤ w ^ MaterialShrink.low t β * (‖T v‖ + ‖T u - T v‖) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (norm_sub_norm_le (T u) (T v)))
        (Real.rpow_nonneg wp.le _)
    _ ≤ _ := by
      rw [mul_add]
      have half : ε^4 ≤ 1/2 :=
        (pow_le_of_le_one he.le he₁ (by decide : 4 ≠ 0)).trans hε.2.le
      exact (add_le_add first (step.trans half)).trans_eq (by ring)

#print axioms next_window
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

