import MHDFourCusp.TiltedJointPackedClock
import MHDFourCusp.TiltedMaterialShrinkTrace

/-!
# Contact at the supremum of regular tilted prefixes

There is no chart at the terminal time in the hypotheses, nor is any
continuous extension to a later comparison horizon required. The only
restart input is the implication for a *positive* spacing floor. The
small incoming cap has its physical exponent 51, not the relaxed 50.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set Filter Topology

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
  {J V : ℝ → Y → ℝ} {m : ℝ → ℝ} {G : Y → ℝ} {i : Family} {a T ε K : ℝ}

/-- The last label is fixed for the entire half-open interval. -/
structure LastSpacing (i : Family) (ε a T : ℝ) (J : ℝ → Y → ℝ)
    (m : ℝ → ℝ) (G : Y → ℝ) : Prop where
  duration : T-a ≤ (51/49)*ε^50
  continuous : Continuous G
  limit : TendstoUniformly J G (𝓝[<] T)
  nonneg : ∀ y, 0 ≤ G y
  cone : ∀ s ∈ Ico a T, ∀ y,
    clockFactor i*ε*(T-s) ≤ J s y-G y ∧ J s y-G y ≤ fastFactor i*ε*(T-s)
  contact : ∃ y, G y = 0 ∧ ∀ s ∈ Ico a T,
    clockFactor i*ε*(T-s) ≤ m s ∧ m s ≤ J s y ∧ J s y ≤ fastFactor i*ε*(T-s)

theorem last_of_rates {S : Set ℝ} (hT : a < T) (he : 0 < ε)
    (hc : Continuous G) (hl : TendstoUniformly J G (𝓝[<] T))
    (hpos : ∀ s ∈ Ico a T, ∀ y, 0 < J s y)
    (hmin : ∀ s ∈ Ico a T, IsLeast (range (J s)) (m s))
    (hcap : m a ≤ (51/50)*i.k*ε^51)
    (hd : ∀ s ∈ Ico a T, ∀ y, HasDerivAt (fun t => J t y) (V s y) s)
    (hin : ∀ y, |V a y + ε*i.k| ≤ K*ε^2)
    (hsmall : K*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hvel : ∀ s ∈ Ico a T, ∀ y, |V s y - V a y| ≤ ε^5)
    (hmax : T ∈ upperBounds S)
    (restart : T ≤ a + (51/49)*ε^50 → ∀ j > (0:ℝ),
      (∀ s ∈ Ico a T, j ≤ m s) → ∃ t ∈ S, T < t) :
    LastSpacing i ε a T J m G := by
  have rate (s) (hs : s ∈ Ico a T) (y) :
      -(fastFactor i*ε) ≤ V s y ∧ V s y ≤ -(clockFactor i*ε) := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp (hin y)
    obtain ⟨h₂,h₃⟩ := abs_le.mp (hvel s hs y)
    unfold clockFactor fastFactor
    constructor <;> linarith only [h₀,h₁,h₂,h₃,hsmall]
  have nn (y : Y) : 0 ≤ G y := by
    apply ge_of_tendsto (hl.tendsto_at y)
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using (hpos s hs y).le
  have cone (s) (hs : s ∈ Ico a T) (y) :
      clockFactor i*ε*(T-s) ≤ J s y-G y ∧ J s y-G y ≤ fastFactor i*ε*(T-s) := by
    have seg (v) (hv : v ∈ Ioo s T) := by
      have sub : Icc a v ⊆ Ico a T := fun _ hu => ⟨hu.1,hu.2.trans_lt hv.2⟩
      exact (spacing_cone (m := m) (J := J) (D := V) (a := a) (T := v)
        (c := clockFactor i*ε) (d := fastFactor i*ε)
        (fun x _ hu => (hd _ (sub hu) x).continuousAt.continuousWithinAt)
        (fun u hu x => ⟨hd u (sub (Ico_subset_Icc_self hu)) x,
          rate u (sub (Ico_subset_Icc_self hu)) x⟩)
        (fun u hu => hmin u (sub hu)) (t := s) ⟨hs.1,hv.1.le⟩).1 y
    have dt : Tendsto (fun v => v-s) (𝓝[<] T) (𝓝 (T-s)) :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    have diff := (tendsto_const_nhds (x := J s y)).sub (hl.tendsto_at y)
    exact ⟨le_of_tendsto_of_tendsto (dt.const_mul _) diff
      (eventually_of_mem (Ioo_mem_nhdsLT hs.2) fun v hv => (seg v hv).1),
      le_of_tendsto_of_tendsto diff (dt.const_mul _)
        (eventually_of_mem (Ioo_mem_nhdsLT hs.2) fun v hv => (seg v hv).2)⟩
  have lower (s) (hs : s ∈ Ico a T) : clockFactor i*ε*(T-s) ≤ m s := by
    obtain ⟨y,hy⟩ := (hmin s hs).1
    exact (cone s hs y).1.trans ((sub_le_self _ (nn y)).trans_eq hy)
  have duration : T-a ≤ (51/49)*ε^50 := by
    apply le_of_mul_le_mul_left _ (mul_pos (clockFactor_pos i) he)
    refine ((lower a ⟨le_rfl,hT⟩).trans hcap).trans ?_
    unfold clockFactor
    linarith only [mul_pos i.k_pos (pow_pos he 51)]
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have zero : G z = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (nn z)
    intro hp
    obtain ⟨t,ht,ht'⟩ := restart (by linarith only [duration]) (G z) hp (by
      intro s hs
      obtain ⟨y,hy⟩ := (hmin s hs).1
      have h := (mul_pos (mul_pos (clockFactor_pos i) he) (sub_pos.mpr hs.2)).le
      exact (hz (mem_univ y)).trans ((sub_nonneg.mp (h.trans (cone s hs y).1)).trans_eq hy))
    exact not_lt_of_ge (hmax ht) ht'
  refine ⟨duration,hc,hl,nn,cone,z,zero,fun s hs =>
    ⟨lower s hs,(hmin s hs).2 ⟨z,rfl⟩,?_⟩⟩
  simpa only [zero,sub_zero] using (cone s hs z).2

omit [CompactSpace Y] [Nonempty Y] in
/-- Every zero, not only a selected minimizing label, lies well inside
the cell. A quadratic incoming floor gives a radius of order ε^(51/2). -/
theorem LastSpacing.zero_label (h : LastSpacing i ε a T J m G) (hT : a < T)
    (he : 0 < ε) {y : Y} {l x : ℝ} (hz : G y = 0) (hf : l*x^2 ≤ J a y) :
    l*x^2 ≤ (fastFactor i*(51/49))*ε^51 := by
  have hh := (h.cone a ⟨le_rfl,hT⟩ y).2
  rw [hz,sub_zero] at hh
  exact ((hf.trans hh).trans (mul_le_mul_of_nonneg_left h.duration
    (mul_pos (fastFactor_pos i) he).le)).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
