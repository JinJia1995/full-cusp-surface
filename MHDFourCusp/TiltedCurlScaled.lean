import MHDFourCusp.TiltedCurlWeight
import MHDFourCusp.SmallDensityScale

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)
open Commutator (splits)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All restored terms of the actual pulled compatibility word are
controlled by the same physical pointwise energy. The scale s is 1 for
the geometry projection and sqrt(J) for the full weakly measured state. -/
theorem pulled_clock_curl_bound_of_size (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m s K Γ S : ℝ) (l : Point → ℝ) (P : Q →L[ℝ] E)
    (hm : 0 < m) (hm' : m ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K) (hΓ : 0 ≤ Γ)
    (hS : 0 ≤ S) (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := E) l) x‖ ≤ Γ)
    (hproj : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (s * ‖P (pulledStateJet q F β x)‖) ≤ K * S) :
    m ^ (power α + 3/10) * (s * ‖lowerClock l α (step none (P ∘ (state q ∘ F))) x‖) ≤
      (2:ℝ)^N * (Γ * (K * S)) := by
  let w := m ^ (power α + 3/10)
  let f := P ∘ (state q ∘ F)
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos hm _).le
  let T := fun a : Word × Word => jet a.1 (clockScalar (F := E) l) x (jet a.2 (step none f) x)
  have hterm (a : Word × Word) (ha : a ∈ splits 1 α) :
      (w * s) * ‖T a‖ ≤ Γ * (K*S) := by
    have hlength := Commutator.order_of_split ha
    obtain ⟨β,γ⟩ := a
    change (β,γ) ∈ splits 1 α at ha
    change 1 ≤ β.length ∧ β.length + γ.length = α.length at hlength
    have hb : 0 < β.length := by omega
    have hn : (none :: γ).length ≤ N := by simp only [List.length_cons]; omega
    have hpower := clock_curl_power ha (List.length_pos_iff.mp hb)
    have hwp : w ≤ m ^ power (none :: γ) := Real.rpow_le_rpow_of_exponent_ge hm hm' hpower
    have hj : jet γ (step none f) x = P (pulledStateJet q F (none :: γ) x) := by
      rw [← jet_cons none γ f]
      exact jet_linear hf P (none :: γ)
    have hdata : w * (s * ‖jet γ (step none f) x‖) ≤ K*S := by
      rw [hj]
      exact (mul_le_mul_of_nonneg_right hwp (mul_nonneg hs (norm_nonneg _))).trans
        (hproj _ (by simp) hn)
    have hT : ‖T (β,γ)‖ ≤ Γ * ‖jet γ (step none f) x‖ :=
      ((jet β (clockScalar (F := E) l) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hclock β hb (by omega)) (norm_nonneg _))
    calc
      _ ≤ (w*s) * (Γ * ‖jet γ (step none f) x‖) :=
        mul_le_mul_of_nonneg_left hT (mul_nonneg hw hs)
      _ = Γ * (w * (s * ‖jet γ (step none f) x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdata hΓ
  have hsum := sum_le (splits 1 α) T (mul_nonneg hw hs) hterm
  have hc : ((splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
  rw [mul_assoc] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ (mul_nonneg hK hS)))

def pulledScaledRaw (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (α : Word) (x : Point) :=
  StripNorm.density N α.length (q.J (F x)) (SmallDensity.scaled ε (pulledStateJet q F α x))
    (pulledPositionJet q F α x)

def pulledScaledDensity (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.positive N, m^(2 * power α) * pulledScaledRaw q F ε N α x

def pulledScaledSize (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  Real.sqrt (pulledScaledDensity q F ε N m x)

theorem pulled_scaled_geometry_and_state (q : Chart) (F : Point → Point) (ε : ℝ) (x : Point)
    {N : ℕ} {m : ℝ} {α : Word} (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (ha : 0 < α.length) (hN : α.length ≤ N) :
    m ^ power α * ‖SmallDensity.scaled ε (pulledStateJet q F α x) - Frame.πH (Fin 2) State (SmallDensity.scaled ε (pulledStateJet q F α x))‖
        ≤ pulledScaledSize q F ε N m x ∧
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖SmallDensity.scaled ε (pulledStateJet q F α x)‖)
        ≤ pulledScaledSize q F ε N m x := by
  have hn (β : Word) : 0 ≤ m ^ (2 * power β) * pulledScaledRaw q F ε N β x :=
    mul_nonneg (Real.rpow_pos_of_pos hm _).le <|
      (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ)
  have hden : 0 ≤ pulledScaledDensity q F ε N m x := Finset.sum_nonneg fun β _ => hn β
  have hterm : m ^ (2 * power α) * pulledScaledRaw q F ε N α x ≤ pulledScaledDensity q F ε N m x :=
    Finset.single_le_sum (f := fun β => m ^ (2 * power β) * pulledScaledRaw q F ε N β x)
      (fun β _ => hn β) (positive_mem ha hN)
  have hw := (Real.rpow_pos_of_pos hm (power α)).le
  constructor
  · apply (Real.le_sqrt (mul_nonneg hw (norm_nonneg _)) hden).mpr
    rw [mul_pow, sq_weight hm.le]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hm _).le).trans hterm
    have hg := StripNorm.geometry_sq (SmallDensity.scaled ε (pulledStateJet q F α x)) (pulledPositionJet q F α x)
    rw [Frame.complement] at hg ⊢
    exact hg.trans (StripNorm.base_le _ _ hJ)
  · apply (Real.le_sqrt (mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hden).mpr
    rw [mul_pow, sq_weight hm.le, mul_pow, Real.sq_sqrt hJ]
    exact (mul_le_mul_of_nonneg_left (StripNorm.full_sq _ _ hJ hJ1)
      (Real.rpow_pos_of_pos hm _).le).trans hterm

/-- The geometry and residual blocks of the same finite scaled density. -/
theorem scaled_curl_blocks (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ : ℝ) (l : Point → ℝ)
    (hm : 0 < m) (hm' : m ≤ 1) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hclockG : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) l) x‖ ≤ Γ)
    (hclockW : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) l) x‖ ≤ Γ) :
    let G := Frame.G (Fin 2) State
    let W := (ContinuousLinearMap.snd ℝ State (Fin 2 → State)).comp (Frame.H (Fin 2) State)
    let S := pulledScaledSize q F ε N m x
    m ^ (power α + 3/10) * (ε * ‖lowerClock l α (step none (G ∘ (state q ∘ F))) x‖) ≤
      (2:ℝ)^N * (Γ * S) ∧
    m ^ (power α + 3/10) * (Real.sqrt (q.J (F x)) *
      ‖lowerClock l α (step none (W ∘ (state q ∘ F))) x‖) ≤ (2:ℝ)^N * (Γ * S) := by
  dsimp only
  let S := pulledScaledSize q F ε N m x
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  constructor
  · refine (pulled_clock_curl_bound_of_size q F x α N m ε 1 Γ S l
      (Frame.G (Fin 2) State) hm hm' he zero_le_one hΓ hS hα hf hclockG ?_).trans_eq ?_
    · intro β hβ hN
      let w := pulledStateJet q F β x
      let z := SmallDensity.scaled ε w
      have hb := (pulled_scaled_geometry_and_state q F ε x hm hJ hJ1 hβ hN).1
      have hz : ε * ‖Frame.G (Fin 2) State w‖ ≤ ‖z - Frame.πH (Fin 2) State z‖ := by
        rw [Frame.complement, Frame.G_apply]
        calc
          _ = ‖(ε • w.2.1)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
          _ ≤ ‖(z.1, z.2.1, (0 : State × (Fin 2 → State)))‖ :=
            (norm_fst_le (z.2.1,(0 : State × (Fin 2 → State)))).trans (norm_snd_le (z.1, (z.2.1, (0 : State × (Fin 2 → State)))))
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left hz (Real.rpow_pos_of_pos hm _).le).trans hb
    · rw [one_mul]
  · refine (pulled_clock_curl_bound_of_size q F x α N m (Real.sqrt (q.J (F x))) 1 Γ S l
      ((ContinuousLinearMap.snd ℝ State (Fin 2 → State)).comp (Frame.H (Fin 2) State))
      hm hm' (Real.sqrt_nonneg _) zero_le_one hΓ hS hα hf hclockW ?_).trans_eq ?_
    · intro β hβ hN
      let w := pulledStateJet q F β x
      let z := SmallDensity.scaled ε w
      have hz : ‖w.2.2.2‖ ≤ ‖z‖ :=
        (norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
      have hb := (pulled_scaled_geometry_and_state q F ε x hm hJ hJ1 hβ hN).2
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))
        (Real.rpow_pos_of_pos hm _).le).trans hb
    · rw [one_mul]

/-- Combine the two clock blocks with the signs of the physical commutators.
The two transverse directions give respectively 2, 8 and 8 one-hit bounds. -/
theorem joint_curl_of_blocks
    (G : Fin 2 → ℝ × (Fin 2 → ℝ)) (W : Fin 2 → Fin 2 → E)
    {a ε r L : ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (hG : ∀ i, a * (ε * ‖G i‖) ≤ L)
    (hW : ∀ i, a * (r * ‖W i‖) ≤ L) :
    a * (ε * (∑ i, |- (G i).1|) +
      ε * (∑ i : Fin 2, ∑ j : Fin 2, |(G i).2 j - (G j).2 i|) +
      r * (∑ i : Fin 2, ∑ j : Fin 2, ‖W i j - W j i‖)) ≤ 18 * L := by
  have hN (i : Fin 2) : a * (ε * |- (G i).1|) ≤ L := by
    rw [abs_neg, ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_fst_le (G i)) he) ha).trans (hG i)
  have hKi (i j : Fin 2) : a * (ε * ‖(G i).2 j‖) ≤ L :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (G i).2 j).trans (norm_snd_le (G i))) he) ha).trans (hG i)
  have hWi (i j : Fin 2) : a * (r * ‖W i j‖) ≤ L :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (W i) j) hr) ha).trans (hW i)
  have hK (i j : Fin 2) : a * (ε * |(G i).2 j - (G j).2 i|) ≤ L + L := by
    rw [← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) he) ha).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (hKi i j) (hKi j i)
  have hR (i j : Fin 2) : a * (r * ‖W i j - W j i‖) ≤ L + L := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr) ha).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (hWi i j) (hWi j i)
  have hn : (∑ i : Fin 2, a * (ε * |- (G i).1|)) ≤ 2 * L := by
    simp only [Fin.sum_univ_two]
    linarith only [hN 0, hN 1]
  have hk : (∑ i : Fin 2, ∑ j : Fin 2, a * (ε * |(G i).2 j - (G j).2 i|)) ≤ 8 * L := by
    simp only [Fin.sum_univ_two]
    linarith only [hK 0 0, hK 0 1, hK 1 0, hK 1 1]
  have hw : (∑ i : Fin 2, ∑ j : Fin 2, a * (r * ‖W i j - W j i‖)) ≤ 8 * L := by
    simp only [Fin.sum_univ_two]
    linarith only [hR 0 0, hR 0 1, hR 1 0, hR 1 1]
  simp only [mul_add, Finset.mul_sum]
  linarith only [hn,hk,hw]

/-- Joint projection estimate for the actual pulled MHD pressure state.
The signed curls agree with the divided-coordinate ones by TiltedCurlSigns. -/
theorem pulled_clock_curl_joint (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ : ℝ) (l : Fin 2 → Point → ℝ)
    (hm : 0 < m) (hm' : m ≤ 1) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (l i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (l i)) x‖ ≤ Γ) :
    let LG (i : Fin 2) := lowerClock (l i) α
      (step none (Frame.G (Fin 2) State ∘ (state q ∘ F))) x
    let LW (i : Fin 2) := lowerClock (l i) α
      (step none (((ContinuousLinearMap.snd ℝ State (Fin 2 → State)).comp
        (Frame.H (Fin 2) State)) ∘ (state q ∘ F))) x
    m ^ (power α + 3/10) * (ε * (∑ i, |- (LG i).1|) +
      ε * (∑ i : Fin 2, ∑ j : Fin 2, |(LG i).2 j - (LG j).2 i|) +
      Real.sqrt (q.J (F x)) * (∑ i : Fin 2, ∑ j : Fin 2, ‖LW i j - LW j i‖)) ≤
        18 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
  dsimp only
  apply joint_curl_of_blocks _ _ (Real.rpow_pos_of_pos hm _).le he (Real.sqrt_nonneg _)
  · intro i
    exact (scaled_curl_blocks q F x α N m ε Γ (l i) hm hm' he hΓ hJ hJ1 hα hf
      (hclockG i) (hclockW i)).1
  · intro i
    exact (scaled_curl_blocks q F x α N m ε Γ (l i) hm hm' he hΓ hJ hJ1 hα hf
      (hclockG i) (hclockW i)).2

/-- Moving the two cut weights across the physical testing pair. -/
theorem curl_weight_pair {m J p b d S C : ℝ}
    (hm : 0 < m) (hmJ : m ≤ J) (hb0 : 0 ≤ b) (hd0 : 0 ≤ d)
    (hS : 0 ≤ S)
    (hb : m ^ p * (Real.sqrt J * b) ≤ S)
    (hd : m ^ (p + 3/10) * d ≤ C * S) :
    m ^ (2*p) * (b*d) ≤ C * (m ^ (-(4/5 : ℝ)) * S^2) := by
  have hp := (Real.rpow_pos_of_pos hm p).le
  have hq := (Real.rpow_pos_of_pos hm (p + 3/10)).le
  have hb' : m ^ p * (Real.sqrt m * b) ≤ S :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmJ) hb0) hp).trans hb
  have hprod := mul_le_mul hb' hd (mul_nonneg hq hd0) hS
  have hcon : m ^ (2*p + 4/5) * (b*d) ≤ C * S^2 := by
    calc
      _ = (m ^ p * (Real.sqrt m * b)) * (m ^ (p + 3/10) * d) := by
        rw [Real.sqrt_eq_rpow]
        have he : 2*p + 4/5 = (p + 1/2) + (p + 3/10) := by ring
        rw [he, Real.rpow_add hm, Real.rpow_add hm]
        ring
      _ ≤ S * (C * S) := hprod
      _ = _ := by ring
  have ht := mul_le_mul_of_nonneg_left hcon
    (Real.rpow_pos_of_pos hm (-(4/5 : ℝ))).le
  have hx : m ^ (-(4/5 : ℝ)) * m ^ (2*p + 4/5) = m ^ (2*p) := by
    rw [← Real.rpow_add hm]
    congr 1 <;> ring
  calc
    _ = m ^ (-(4/5 : ℝ)) * (m ^ (2*p + 4/5) * (b*d)) := (congrArg (fun h : ℝ => h * (b*d)) hx.symm).trans (mul_assoc _ _ _)
    _ ≤ m ^ (-(4/5 : ℝ)) * (C * S^2) := ht
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
