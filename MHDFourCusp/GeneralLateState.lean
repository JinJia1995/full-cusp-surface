import MHDFourCusp.GeneralJetCompression

/-!
# The outgoing state jet over the full long interval

In each of the eight physical slots the state time derivative is
bounded by the weak amplitude. The same estimate holds after one
or two label derivatives. In particular the first variation of the
state at separation is preserved up to an error of order ε².
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α event Entrance)
open PlaneFlow (Below)
open PlaneEquations (Point Field Scalar pulled)
open scoped ContDiff

theorem Triple.long_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} {G : Triple E} {r t D L ε a : ℝ}
    (ht : r ≤ t) (hL : t-r ≤ L/ε) (he : 0 < ε) (hD : 0 ≤ D)
    (h : ∀ s ∈ Icc r t, ∀ᶠ y in 𝓝 (s,a), ContDiffAt ℝ ∞ F y)
    (hb : ∀ s ∈ Icc r t, ‖lift (0,1) (dir (1,0) F) (s,a) - G‖ ≤ D*ε^3) :
    ‖lift (0,1) F (t,a) - lift (0,1) F (r,a) - (t-r) • G‖ ≤ D*L*ε^2 := by
  let f := fun s => lift (0,1) F (s,a) - s • G
  have hd (s) (hs : s ∈ Icc r t) :
      HasDerivWithinAt f (lift (0,1) (dir (1,0) F) (s,a)-G) (Icc r t) s := by
    have hu := (has_time (h s hs)).sub ((hasDerivAt_id' s).smul_const G)
    rw [one_smul] at hu
    exact hu.hasDerivWithinAt
  have hh := (convex_Icc r t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)] at hh
  rw [show lift (0,1) F (t,a) - lift (0,1) F (r,a) - (t-r) • G = f t - f r by
    unfold f; rw [sub_smul]; abel]
  exact hh.trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq
    (by field_simp; ring))

theorem state_rate {i : Family} {U : Field} {x : Scalar} {z : Point} {M ε : ℝ}
    (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (pulled U x) y)
    (hb : Mixed.Bounds i U x z 2 3 M ε) :
    ‖lift (0,1) (dir (1,0) (pulled U x)) z‖ ≤ 3*M*ε^3 := by
  have hc (l : Slot) : ‖linear (coord l)
      (lift (0,1) (dir (1,0) (pulled U x)) z)‖ ≤ M*ε^3 := by
    have he : dir (1,0) (coord l ∘ pulled U x) =ᶠ[𝓝 z]
        coord l ∘ dir (1,0) (pulled U x) := by
      filter_upwards [h] with y hy
      exact congrArg (fun q : Triple ℝ => q.2.1) (lift_linear (1,0) (coord l) hy)
    rw [←lift_linear _ _ (dir_smooth _ h.self_of_nhds),←lift_congr (0,1) he]
    exact label_le fun k hk => hb (.stateTime l) k 0 hk
  rw [mul_assoc]
  refine Triple.norm_le.mpr ⟨slot_norm fun l => ?_,slot_norm fun l => ?_,slot_norm fun l => ?_⟩
  · exact (scalar_le.mp (hc l)).1
  · exact (scalar_le.mp (hc l)).2.1
  · exact (scalar_le.mp (hc l)).2.2

theorem outgoing_state {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ δ L : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (hz : K ⊆ zone)
    (hK : ∀ p, background (b p) ∈ K)
    (e : Entrance K τ A δ) (ha : R * Entry.radius δ 3 < A)
    (hA : R ≤ A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε → ∀ i, |α U i z| ≤ A →
        let a := α U i z
        ‖lift (0,1) (pulled U (X U i)) (z.1,a) -
          constant (background (b p)) - ε • columnJet (b p) (φ p) i a‖ ≤ E*ε^2 := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  obtain ⟨B,hB,inlet⟩ := entrance_jets hb hc h hf hr hs hk hv ho hK hA ht
  obtain ⟨M,hM,region⟩ := regional_mixed hb hc h hf hr hs 2 (by decide : 2 ≤ 3) hk hz e ha hl
  refine ⟨3*M*L+B,by positivity,?_⟩
  filter_upwards [inlet,region,self_mem_nhdsWithin] with ε bound reg he
  have he' : 0 < ε := he
  intro p T U bg hp h₀ z hbelow hτ hL i hi
  let a := α U i z
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left e.time_pos.le
  have below (s) (hy : s ∈ Icc τ z.1) := bg.event_below i hbelow (sub hy)
  have same (s) (hy : s ∈ Icc τ z.1) := bg.own_label i hbelow (sub hy)
  have sm (s) (hy : s ∈ Icc τ z.1) :=
    (smooth_ray bg hbelow i (sub hy)).mono fun _ h => h.2.2
  have rate (s) (hy : s ∈ Icc τ z.1) :
      ‖lift (0,1) (dir (1,0) (pulled U (X U i))) (s,a) - 0‖ ≤ 3*M*ε^3 := by
    have hh := reg p T U bg hp h₀ _ (below s hy) hy.1 ((sub_le_sub_right hy.2 τ).trans hL)
    have bb := (hh.2.2.2 i (by rwa [same s hy])).2
    rw [show Bootstrap.q (α U) i (event U i z s) = (s,a) by exact Prod.ext rfl (same s hy)] at bb
    rw [sub_zero]
    exact state_rate (sm s hy) bb
  have hd := Triple.long_bound hτ hL he' (by positivity) sm rate
  rw [smul_zero,sub_zero] at hd
  have hh := bound p T U bg hp h₀ _ (below τ (left_mem_Icc.mpr hτ)) rfl i
    (by rwa [same τ (left_mem_Icc.mpr hτ)])
  rw [same τ (left_mem_Icc.mpr hτ)] at hh
  have hj := hh.2.2
  let w := lift (0,1) (pulled U (X U i)) (τ,a)
  let u := constant (background (b p))
  let v := ε • columnJet (b p) (φ p) i a
  change ‖lift (0,1) (pulled U (X U i)) (z.1,a) - u - v‖ ≤ _
  rw [show ∀ z : Triple State, z-u-v = (z-w) + (w-u-v) by intro y; abel]
  exact (norm_add_le _ _).trans ((add_le_add hd hj).trans_eq (by ring))

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.outgoing_state
