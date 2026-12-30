import MHDFourCusp.TiltedJointContact

/-!
# A common order and amplitude for four continued positive windows

A window supplies initial data, a continuous minimum through the
comparison horizon, and differential tests ONLY on positive prefixes
with trial energy at most 4B. The horizon may be clipped at the first
zero by continuous extension of the spacing. No value or continuity of
the energy at that zero is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set
open Closing (combinedRate)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Nothing in this input asserts a time-integrated estimate, a first
zero, a bound on the drift, or a uniform rate of the minimum. -/
structure Window (i : Family) (ε K R U L B G₉ G₄ G₁ : ℝ)
    (J D : ℝ → X → ℝ) (m F W : ℝ → ℝ) (a b Λ : ℝ) : Prop where
  ordered : a ≤ b
  horizon : m a ≤ clockFactor i*ε*(b-a)
  joint : Continuous (fun z : ℝ × X => J z.1 z.2)
  speed : Continuous (fun z : ℝ × X => D z.1 z.2)
  least : ∀ s ∈ Icc a b, IsLeast (range (J s)) (m s)
  minimum : ContinuousOn m (Icc a b)
  deriv : ∀ s ∈ Ico a b, (∀ u ∈ Icc a s, 0 < m u) →
    ∀ z, HasDerivAt (fun v => J v z) (D s z) s
  incoming : 0 < m a
  cap : m a ≤ 1
  start : m a ≤ R*ε^50
  entry : ∀ z, |D a z + ε*i.k| ≤ K*ε^2
  initial : F a ≤ B
  costs : 0 ≤ U ∧ 0 ≤ G₉ ∧ 0 ≤ G₄ ∧ 0 ≤ G₁ ∧ 0 ≤ Λ ∧ Λ*ε^4 ≤ L
  regular : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, 0 < m s) →
    ContinuousOn F (Icc a t) ∧ ContinuousOn W (Icc a t) ∧
      ∀ s ∈ Icc a t, 0 ≤ F s ∧ 0 ≤ W s
  test : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, F s ≤ 4*B) →
    Time.Clock m a t (clockFactor i*ε) →
    (∀ s ∈ Ico a t, ∀ v, HasDerivWithinAt m v (Ici s) s →
      ∀ z, -D s z / J s z ≤ (101/100)*(-v/m s)) →
    ∀ s ∈ Ico a t,
      (∀ z, ∃ w, HasDerivWithinAt (fun u => D u z) w (Ici s) s ∧
        |w| ≤ U/ε * m s ^ (-(1:ℝ)/2)) ∧
      ∃ v, HasDerivWithinAt F v (Ici s) s ∧
        v + W s ≤ combinedRate G₉ G₄ G₁ (m s)*F s + Λ

variable {J D : ℝ → X → ℝ} {m F W : ℝ → ℝ} {a b ε K R B L Λ U G₉ G₄ G₁ : ℝ}
  {i : Family}

/-- Both sides of the spacing cone and the regular-prefix integral
hold up to the same first contact. -/
theorem Window.contact (h : Window i ε K R U L B G₉ G₄ G₁ J D m F W a b Λ)
    (he : 0 < ε) (hB : 0 < B)
    (hs : K*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hd : (2*U/clockFactor i)*Real.sqrt R*ε^23 ≤ ε^5/2)
    (hf : L*(R/clockFactor i)*ε^45 ≤ B/2)
    (hex : exponentBound (clockFactor i) R ε G₉ G₄ G₁ ≤ Real.log 2) :
    ∃ T ∈ Ioc a b, m T = 0 ∧ (∃ z, J T z = 0) ∧
      (∀ t ∈ Icc a T,
        (∀ z, clockFactor i*ε*(T-t) ≤ J t z - J T z ∧
          J t z - J T z ≤ fastFactor i*ε*(T-t)) ∧
        clockFactor i*ε*(T-t) ≤ m t ∧ m t ≤ fastFactor i*ε*(T-t)) ∧
      ∀ t ∈ Ico a T, 0 < m t ∧ (∀ z, |D t z - D a z| ≤ ε^5/2) ∧
        F t + (∫ u in a..t, W u) ≤ 2*(F a + L*(R/clockFactor i)*ε^45) := by
  obtain ⟨hu,h₉,h₄,h₁,hΛ,hL⟩ := h.costs
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left (h.incoming.le.trans h.start) (pow_pos he 50)
  have close (t) (ht : t ∈ Icc a b) (hp : ∀ s ∈ Icc a t, 0 < m s) := by
    have slab : Spacing.Slab J D m a t :=
      ⟨h.joint,h.speed,fun u hv => h.deriv u ⟨hv.1,hv.2.trans_le ht.2⟩
        (fun s hs' => hp s (Icc_subset_Icc_right hv.2.le hs')),
        fun u hv => h.least u (Icc_subset_Icc_right ht.2 hv)⟩
    obtain ⟨cf,cw,hn⟩ := h.regular t ht hp
    exact close_joint slab ht.1 he hR hB hu hs hd hf h.cap h.start
      (fun s hmem z => (hp s hmem).trans_le ((slab.least s hmem).2 ⟨z,rfl⟩))
      h.entry cf cw hn h.initial h₉ h₄ h₁ hex hΛ hL
      (fun u hv => h.test u (Icc_subset_Icc_right ht.2 hv))
  obtain ⟨T,hT,ez,hp⟩ := first_spacing_zero h.minimum h.incoming h.ordered h.horizon
    (fun hall => (close b (right_mem_Icc.mpr h.ordered) hall).1)
  have hp' (t) (ht : t ∈ Ico a T) (s) (hx : s ∈ Icc a t) : 0 < m s :=
    hp s ⟨hx.1,hx.2.trans_lt ht.2⟩
  have bound (t) (ht : t ∈ Ico a T) :=
    (close t ⟨ht.1,ht.2.le.trans hT.2⟩ (hp' t ht)).2.2 t (right_mem_Icc.mpr ht.1)
  obtain ⟨z,hz⟩ := (h.least T ⟨hT.1.le,hT.2⟩).1
  refine ⟨T,hT,ez,⟨z,hz.trans ez⟩,?_,fun t ht => ⟨hp t ht,bound t ht⟩⟩
  intro t ht
  have hj (x : X) : Continuous (fun s => J s x) := h.joint.comp (continuous_id.prodMk continuous_const)
  have hc := spacing_cone (D := D) (m := m) (c := clockFactor i*ε) (d := fastFactor i*ε)
    (fun x => (hj x).continuousOn) (by
      intro s hu x
      refine ⟨h.deriv s ⟨hu.1,hu.2.trans_le hT.2⟩ (hp' s hu) x,?_⟩
      obtain ⟨h₀,h₁'⟩ := abs_le.mp (h.entry x)
      obtain ⟨h₂,h₃⟩ := abs_le.mp ((bound s hu).1 x)
      unfold fastFactor clockFactor
      constructor <;> linarith only [h₀,h₁',h₂,h₃,hs,pow_pos he 5])
    (fun s hu => h.least s (Icc_subset_Icc_right hT.2 hu)) ht
  rwa [ez,sub_zero] at hc

/-- The radius for propagation of the entrance collar involves no
higher derivatives and no terminal spacing. -/
theorem four_collar_margin (R η : Family → ℝ) (hh : ∀ i, 0 < η i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ i : Family,
      fastFactor i * (R i / clockFactor i) * ε^46 ≤ η i := by
  apply four_radii
  intro i
  let f := fun ε : ℝ => fastFactor i * (R i / clockFactor i) * ε^46
  have hc : Continuous f := by unfold f; fun_prop
  have hz : f 0 < η i := by simpa [f] using hh i
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) 0 hz
  refine ⟨δ/2,by positivity,fun ε he hε => le_of_lt (hb ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
  linarith only [hδ,hε]

/-- Simultaneous *conditional* first contact. All order-dependent costs
and the collar width are allowed to vary across families. Even the
compact label spaces and the time horizons can differ. -/
theorem four_contact (critical : Family → ℝ)
    (K R U L B η : ℕ → Family → ℝ) (g₉ g₄ g₁ : ℕ → Family → ℝ → ℝ)
    (hB : ∀ N i, 0 < B N i) (hη : ∀ N i, 0 < η N i)
    (h₉ : ∀ N i, Continuous (g₉ N i)) (h₄ : ∀ N i, Continuous (g₄ N i))
    (h₁ : ∀ N i, Continuous (g₁ N i)) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ ε, 0 < ε → ε ≤ δ → ∀ i : Family,
      (∀ p : ℝ, p ≤ N → 1 < Weights.b (Weights.s₀ 3) N p -
        (1+1/20)*p - critical i*ε/(2*(clockFactor i*ε))) ∧
      ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
        {J D : ℝ → Y → ℝ} {m F W : ℝ → ℝ} {a b Λ : ℝ},
        Window i ε (K N i) (R N i) (U N i) (L N i) (B N i)
          (g₉ N i ε) (g₄ N i ε) (g₁ N i ε) J D m F W a b Λ →
        ∃ T ∈ Ioc a b, m T = 0 ∧ (∃ z, J T z = 0) ∧
          T-a ≤ R N i/clockFactor i * ε^49 ∧
          (∀ t ∈ Icc a T, clockFactor i*ε*(T-t) ≤ m t ∧ m t ≤ fastFactor i*ε*(T-t) ∧
            ∀ z, 2*η N i*ε^4 ≤ J a z → η N i*ε^4 ≤ J t z) ∧
          ∀ t ∈ Ico a T, 0 < m t ∧ (∀ z, |D t z - D a z| ≤ ε^5/2) ∧
            F t + (∫ u in a..t, W u) ≤ 2*(F a + L N i*(R N i/clockFactor i)*ε^45) := by
  obtain ⟨n,hn,choose⟩ := four_choices critical K R U L B g₉ g₄ g₁ hB h₉ h₄ h₁
  refine ⟨n,hn,?_⟩
  intro N hN
  obtain ⟨d,hd,hd₁,hs⟩ := choose N hN
  obtain ⟨r,hr,_,hc⟩ := four_collar_margin (R N) (η N) (hη N)
  refine ⟨min d r,lt_min hd hr,(min_le_left _ _).trans hd₁,?_⟩
  intro ε he hε i
  obtain ⟨h₀,h₁'⟩ := le_min_iff.mp hε
  obtain ⟨ho,hk,hu,hl,hg⟩ := hs ε he h₀ i
  refine ⟨ho,?_⟩
  intro Y _ _ J D m F W a b Λ w
  obtain ⟨T,hT,hm,hz,hcone,hbound⟩ := w.contact he (hB N i) hk hu hl hg
  have ha := hcone a (left_mem_Icc.mpr hT.1.le)
  have ht : T-a ≤ R N i/clockFactor i * ε^49 := by
    have hpos := clockFactor_pos i
    apply le_of_mul_le_mul_left _ (mul_pos hpos he)
    exact (ha.2.1.trans w.start).trans_eq (by field_simp; ring)
  refine ⟨T,hT,hm,hz,ht,?_,hbound⟩
  intro t hmem
  have cp := hcone t hmem
  refine ⟨cp.2.1,cp.2.2,fun z hentry => ?_⟩
  have hj := (mul_nonneg (mul_pos (clockFactor_pos i) he).le (sub_nonneg.mpr hmem.2)).trans
    (cp.1 z).1
  exact (collar_survives he (hc ε he h₁' i) ht hentry (ha.1 z).2).trans (sub_nonneg.mp hj)

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
