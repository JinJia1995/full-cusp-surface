import MHDFourCusp.TiltedMaterialShrinkPacked
import MHDFourCusp.TiltedJointHorizon

/-!
# The clock from the packed integral on a shrinking cell

On trial prefixes the velocity stays within 2 ε⁵ of its incoming
value. This gives a clock and decreases every individual spacing.
Hence the packed strip inequality applies without a terminal spacing
constant. Its first time letter improves the trial drift to ε⁵. This
removes the clock and upper-spacing hypotheses of the strip inequality.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set Filter Topology MeasureTheory
open MaterialShrink (normalUnits packed packed_window)
open Cusp.Chain (mixed)
open Cusp.Cell (cellVolume)
open scoped ContDiff

theorem clock_by_improvement {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {J V : ℝ → Y → ℝ} {m : ℝ → ℝ} {a b ε K : ℝ} {i : Family}
    (h : Spacing.Slab J V m a b) (hab : a ≤ b) (he : 0 < ε)
    (hsmall : K*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hpos : ∀ s ∈ Icc a b, ∀ z, 0 < J s z)
    (hupper : ∀ z, J a z ≤ 1) (hin : ∀ z, |V a z + ε*i.k| ≤ K*ε^2)
    (improve : ∀ t ∈ Icc a b, Time.Clock m a t (clockFactor i*ε) →
      (∀ s ∈ Icc a t, ∀ z, J s z ≤ 1) →
      (∀ s ∈ Icc a t, ∀ z, |V s z - V a z| ≤ 2*ε^5) →
      ∀ z, |V t z - V a z| ≤ ε^5) :
    Time.Clock m a b (clockFactor i*ε) ∧
    (∀ s ∈ Icc a b, ∀ z, J s z ≤ 1) ∧
    (∀ s ∈ Icc a b, ∀ z, |V s z - V a z| ≤ ε^5) ∧
    ∀ s ∈ Ico a b, ∀ v, HasDerivWithinAt m v (Ici s) s →
      ∀ z, -V s z / J s z ≤ (101/100)*(-v/m s) := by
  let d : C(ℝ × Y, ℝ) := ⟨fun p => V p.1 p.2,h.speed⟩
  let g := fun s => ‖d.curry s - d.curry a‖ - 2*ε^5
  have hg : Continuous g :=
    (d.curry.continuous.sub continuous_const).norm.sub continuous_const
  have ga : g a < 0 := by simp [g,he]
  have hinit : m a ≤ 1 := by
    obtain ⟨z,hz⟩ := (h.least a (left_mem_Icc.mpr hab)).1
    exact hz.symm.le.trans (hupper z)
  have step (t) (ht : t ∈ Icc a b) (hbar : ∀ s ∈ Icc a t, g s ≤ 0) := by
    have inc := Icc_subset_Icc_right (a := a) ht.2
    have slab : Spacing.Slab J V m a t :=
      ⟨h.joint,h.speed,fun s hs => h.deriv s ⟨hs.1,hs.2.trans_le ht.2⟩,
        fun s hs => h.least s (inc hs)⟩
    have drift (s) (hs : s ∈ Icc a t) (z) : |V s z - V a z| ≤ 2*ε^5 :=
      ((d.curry s - d.curry a).norm_coe_le_norm z).trans (sub_nonpos.mp (hbar s hs))
    have rate (s) (hs : s ∈ Ico a t) (z) : V s z ≤ -(clockFactor i*ε) := by
      have h₀ := (abs_le.mp (hin z)).2
      have h₁ := (abs_le.mp (drift s (Ico_subset_Icc_self hs) z)).2
      unfold clockFactor
      linarith only [h₀,h₁,hsmall]
    have hc := Spacing.clock slab ht.1 (mul_pos (clockFactor_pos i) he) hinit
      (fun s hs => hpos s (inc hs)) rate
    have upper (s) (hs : s ∈ Icc a t) (z) : J s z ≤ 1 := by
      have cj : Continuous (fun u => J u z) := h.joint.comp (continuous_id.prodMk continuous_const)
      refine le_trans (Time.nonincrease hs.1 cj.continuousOn ?_) (hupper z)
      intro u hu
      have hu' : u ∈ Ico a t := ⟨hu.1,hu.2.trans_le hs.2⟩
      exact ⟨_,(slab.deriv u hu' z).hasDerivWithinAt,
        (rate u hu' z).trans (neg_nonpos.mpr hc.rate.le)⟩
    exact And.intro upper (improve t ht hc upper drift)
  have strict := Continuation.first_contact hg.continuousOn ga (by
    intro t ht hbar
    have small : ‖d.curry t - d.curry a‖ ≤ ε^5 :=
      (ContinuousMap.norm_le _ (by positivity)).mpr (step t ht hbar).2
    exact sub_neg.mpr (by linarith only [small,pow_pos he 5]))
  have finalStep (t) (ht : t ∈ Icc a b) := step t ht fun s hs =>
    (strict s (Icc_subset_Icc_right ht.2 hs)).le
  obtain ⟨hc,sign⟩ := clock_from_entry (K := K) (i := i) h hab he
    (by linarith only [hsmall,pow_pos he 5]) hinit hpos hin
    (fun s hs => (finalStep s (Ico_subset_Icc_self hs)).2)
  exact ⟨hc,(finalStep b (right_mem_Icc.mpr hab)).1,fun s hs => (finalStep s hs).2,sign⟩

/-- Propagation of the lower bound on any fixed set of entrance
labels, already on the weaker, doubled drift barrier. -/
theorem trial_collar {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {J V : ℝ → Y → ℝ} {m : ℝ → ℝ} {a b u s ε K R η : ℝ} {i : Family}
    (h : Spacing.Slab J V m a b) (hu : u ∈ Icc a b)
    (hc : Time.Clock m a u (clockFactor i*ε)) (he : 0 < ε)
    (hsmall : K*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hmargin : fastFactor i * (R/clockFactor i) * ε^46 ≤ η)
    (hcap : m a ≤ R*ε^50) (hin : ∀ z, |V a z + ε*i.k| ≤ K*ε^2)
    (hd : ∀ t ∈ Icc a u, ∀ z, |V t z - V a z| ≤ 2*ε^5)
    (hs : s ∈ Icc a u) (z : Y) (hf : 2*η*ε^4 ≤ J a z) :
    η*ε^4 ≤ J s z := by
  apply collar_survives he hmargin (clock_duration hc (clockFactor_pos i) he hcap hs) hf
  have cj (x : Y) : Continuous (fun v => J v x) := h.joint.comp (continuous_id.prodMk continuous_const)
  have hcone := spacing_cone (D := V) (m := m) (c := clockFactor i*ε) (d := fastFactor i*ε)
    (fun x => (cj x).continuousOn) (by
      intro t ht x
      have hi : t ∈ Icc a u := ⟨ht.1,ht.2.le.trans hs.2⟩
      refine ⟨h.deriv t ⟨ht.1,ht.2.trans_le (hs.2.trans hu.2)⟩ x,?_⟩
      obtain ⟨h₀,h₁⟩ := abs_le.mp (hin x)
      obtain ⟨h₂,h₃⟩ := abs_le.mp (hd t hi x)
      unfold fastFactor clockFactor
      constructor <;> linarith only [h₀,h₁,h₂,h₃,hsmall])
    (fun t ht => h.least t (Icc_subset_Icc_right (hs.2.trans hu.2) ht))
    (left_mem_Icc.mpr hs.1)
  exact (hcone.1 z).2

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Fintype κ] [DecidableEq κ]

/-- The spatial endpoints, the order and the physical fields are chosen
after ε. J and V are continuous representatives of the spacing and the
time jet on the closed slab, not a smooth extension of the solution. -/
theorem packed_clock (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (E H Δ P B₀ K : ℝ) (hH : 0 ≤ H) (hd : 0 < Δ) (hp : 0 < P) (hB₀ : 0 ≤ B₀)
    (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ a b : Strip.Point 2, Icc a b ⊆ Icc A B → (∀ j, a j < b j) →
      Δ*ε^2 ≤ b 0 - a 0 → P ≤ (b 1 - a 1) * (b 2 - a 2) →
    ∀ (s₀ s₁ : ℝ) (m : ℝ → ℝ) (N : ℕ) (f : D → Frame.Q (Fin 2) X)
      (j : D → ℝ) (q : List κ → D → ℝ) (J V : ℝ → Icc a b → ℝ),
      s₀ ≤ s₁ → 16 ≤ N → m s₀ ≤ H*ε^50 → Spacing.Slab J V m s₀ s₁ →
      (∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b,
        let x := s • e t + L y.val
        J s y = j x ∧ V s y = (mixed e [t] f x).2.1.1 ∧ 0 < J s y ∧
          ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u) →
      (∀ y, J s₀ y ≤ 1 ∧ |V s₀ y + ε*i.k| ≤ K*ε^2) →
      (∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖mixed e β (normalUnits ε ∘ f) (s₀ • e t + L y.val)‖ ≤ B₀) →
      (∀ u ∈ Icc s₀ s₁, Time.Clock m s₀ u (clockFactor i*ε) →
        (∀ s ∈ Icc s₀ u, ∀ y, J s y ≤ 1) →
        (∀ s ∈ Icc s₀ u, ∀ y, |V s y - V s₀ y| ≤ 2*ε^5) →
        ∀ s ∈ Icc s₀ u,
          let d := fun y : Icc a b => packed e t f j q ε (m s) N (s • e t + L y.val)
          Integrable d (cellVolume a b) ∧ (∫ y, d y ∂cellVolume a b) ≤ E) →
      Time.Clock m s₀ s₁ (clockFactor i*ε) ∧
      (∀ s ∈ Icc s₀ s₁, ∀ y, J s y ≤ 1) ∧
      (∀ s ∈ Icc s₀ s₁, ∀ y, |V s y - V s₀ y| ≤ ε^5) ∧
      ∀ s ∈ Ico s₀ s₁, ∀ v, HasDerivWithinAt m v (Ici s) s →
        ∀ y, -V s y / J s y ≤ (101/100)*(-v/m s) := by
  obtain ⟨r,hr,hr₁,margin⟩ := four_clock_margin (fun _ => K+1)
  filter_upwards [Ioo_mem_nhdsGT hr,packed_window (X := X) A B L e t p hspace hL
    E H (clockFactor i) Δ P B₀ hH (clockFactor_pos i) hd hp hB₀] with ε hε hw
  intro a b hsub hab hwidth harea s₀ s₁ m N f j q J V hs hN hstart slab hfield hin hi mass
  have he : 0 < ε := hε.1
  have he₁ := hε.2.le.trans hr₁
  have hsmall : K*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε := by
    have hpow : ε^5 ≤ ε^2 := pow_le_pow_of_le_one he.le he₁ (by decide)
    linarith only [margin ε he hε.2.le i,hpow]
  refine clock_by_improvement slab hs he hsmall (fun s hu y => (hfield s hu y).2.2.1)
    (fun y => (hin y).1) (fun y => (hin y).2) ?_
  intro u hu hc upper drift y
  have inc := Icc_subset_Icc_right (a := s₀) hu.2
  have cap (s) (ht : s ∈ Icc s₀ u) (z : Icc a b) : j (s • e t + L z.val) ∈ Icc (m s) 1 := by
    rw [← (hfield s (inc ht) z).1]
    exact ⟨(slab.least s (inc ht)).2 ⟨z,rfl⟩,upper s ht z⟩
  have h := hw a b hsub hab hwidth harea s₀ u _ m N f j q he₁ le_rfl hN hstart hc cap
    (fun s ht z => (hfield s (inc ht) z).2.2.2) (mass u hu hc upper drift) hi
  have ha := left_mem_Icc.mpr hs
  rw [(hfield u hu y).2.1,(hfield s₀ ha y).2.1,← Real.norm_eq_abs]
  let w := mixed e [t] f (u • e t + L y.val) - mixed e [t] f (s₀ • e t + L y.val)
  exact ((norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))).trans
    (((h u (right_mem_Icc.mpr hu.1) y [t]).1 (by simp)).1)

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
