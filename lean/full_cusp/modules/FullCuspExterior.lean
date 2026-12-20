import FullCuspStrong
import FullCuspFamily

/-!
# One exterior gradient bound for all clock cuts

The slice estimate for each comparison field is used on a bounded
longitudinal slab. Its constant is chosen before the clock. The
augmented equation supplies the time derivative on that slab. Beyond
it, the physical component is locally constant by finite propagation.
-/

namespace Cusp.FullClock
open Set Filter Cartesian Chain Branch FullCurrent
open scoped ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

section Slab

/-- Choose a single Sobolev constant before selecting a solution.
The evolving exterior comparison fields may depend on the datum. -/
theorem slab_bound [FiniteDimensional ℝ E] (prof : Profile A f w x₀ Ω)
    {ℓ : E →L[ℝ] ℝ} (g : GraphSetup A D Ω f w x₀ ℓ)
    {L : ℝ} (hL : 0 < L) (Dext : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N τ ξ ρ r outer S F},
      GraphApproximation g per_pos N τ ξ ρ r Dext outer S F →
      ∀ x, time 2 x ∈ Ioo (Plane.T w x₀ - τ) S →
        |longitudinal 2 x| ≤ L → 2*r < |longitudinal 2 x - g.ref.track (Plane.T w x₀) 0| →
        ∀ j : Fin 3, ‖fderiv ℝ F x (e (some j))‖ ≤ C := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,hC,estimate⟩ := slab_uniform g.ref.width per_pos prof L hL Dext
  refine ⟨C,hC,?_⟩
  intro N τ ξ ρ r outer S F G x hx hl far j
  have reg : time 2 x ∈ Ioo 0 S := ⟨G.hs.trans hx.1,hx.2⟩
  have window : time 2 x ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ) :=
    ⟨hx.1.le,hx.2.le.trans G.htb⟩
  apply TerminalUpgrade.exterior_jet_bound G.sol reg C (some j) (Y := G.Yᵢ)
  · filter_upwards [G.lim.eventually (lt_mem_nhds hx.2)] with i hi
    have eq : Reg.full (time 2) (Plane.T w x₀ - τ) (G.Uᵢ i) (G.Wᵢ i) =ᶠ[𝓝 x] G.Wᵢ i := by
      filter_upwards [((time 2).continuous.tendsto x).eventually (lt_mem_nhds hx.1)] with z hz
      exact if_neg (not_le.mpr hz)
    exact eq.trans (G.hfar i x ⟨hx.1.le,hi⟩ far)
  · intro i
    exact (estimate (G.Yᵢ i) (G.hy i) (G.hper i) outer x hl
      (G.hslab i _ window)).2 [some j] (by simp) (by simp)

/-- A bound on the full time row over a compact set. -/
theorem time_bound (sys : Symmetric A D B Ω) {K : Set E} (compact : IsCompact K)
    (safe : K ⊆ Ω) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {F : Space 2 → E} {x : Space 2},
      F x ∈ K → equation A D F x →
      (∀ j : Fin 3, ‖fderiv ℝ F x (e (some j))‖ ≤ C) →
      ‖fderiv ℝ F x (e none)‖ ≤ M := by
  have hA : ContinuousOn A K :=
    fun z hz => (sys.longitudinal _ (safe hz)).continuousAt.continuousWithinAt
  have hD (i : Fin 2) : ContinuousOn (D i) K :=
    fun z hz => (sys.transverse i _ (safe hz)).continuousAt.continuousWithinAt
  obtain ⟨a,ha⟩ := compact.exists_bound_of_continuousOn hA
  choose c hc using fun i => compact.exists_bound_of_continuousOn (hD i)
  refine ⟨|a| * C + ∑ i, |c i| * C, by positivity, ?_⟩
  intro F x hK heq all
  rw [equation,add_assoc,add_eq_zero_iff_eq_neg] at heq
  rw [heq,norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · exact ((A (F x)).le_opNorm _).trans
      (mul_le_mul ((ha _ hK).trans (le_abs_self _)) (all _) (norm_nonneg _) (abs_nonneg _))
  · exact Finset.sum_le_sum fun i _ => ((D i (F x)).le_opNorm _).trans
      (mul_le_mul ((hc i _ hK).trans (le_abs_self _)) (all _) (norm_nonneg _) (abs_nonneg _))

end Slab

section CoordinateChange

open FullShear
variable {H : Set (V E)} {F : Space 2 → V E} {d : Plane → ℝ} {S : ℝ}

/-- Compactness controls the ratio between a transverse slope and
the time scale for the clock realized at an augmented state. -/
theorem ratio_bound (compact : IsCompact H) (safe : H ⊆ JΩ D B Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ H, ∀ i : Fin 2,
      |kCoeff (Aug.passive z) i * (1 + dCoeff (Aug.passive z))⁻¹| ≤ K := by
  have h₀ : ContinuousOn (fun z : V E => (1 + dCoeff (Aug.passive z))⁻¹) H :=
    ((Aug.scale_smooth dCoeff).continuous.continuousOn).inv₀ fun z hz => (safe hz).2.1.ne'
  have h₁ (i : Fin 2) : ContinuousOn
      (fun z : V E => kCoeff (Aug.passive z) i * (1 + dCoeff (Aug.passive z))⁻¹) H :=
    ((continuous_apply i).comp (kCoeff.continuous.comp
      (Aug.passive (E := E) (W := W)).continuous)).continuousOn.mul h₀
  choose k hk using fun i => compact.exists_bound_of_continuousOn (h₁ i)
  refine ⟨∑ i, |k i|, by positivity, ?_⟩
  intro z hz i
  rw [← Real.norm_eq_abs]
  exact ((hk i z hz).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |k j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem push_gradient {x : Space 2} {C K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hd : ContDiff ℝ ∞ d) (pos : 0 < lapse d x) (reg : DifferentiableAt ℝ F (toTilt d x))
    (spatial : ∀ j : Fin 3, ‖fderiv ℝ F (toTilt d x) (e (some j))‖ ≤ C)
    (temporal : ‖fderiv ℝ F (toTilt d x) (e none)‖ ≤ M)
    (ratio : ∀ i, |slope d (toTilt d x) i * (lapse d x)⁻¹| ≤ K) :
    spatialGradSize (u F d) x ≤ 3 * (C + K*M) := by
  have dh : ContDiffAt ℝ 1 d (transverse x) := hd.contDiffAt.of_le (by simp)
  have dp := (Aug.physical (E := E) (W := W)).differentiableAt.comp (toTilt d x) reg
  have project (v) :
      ‖fderiv ℝ (Aug.physical ∘ F) (toTilt d x) v‖ ≤ ‖fderiv ℝ F (toTilt d x) v‖ := by
    rw [((Aug.physical (E := E) (W := W)).hasFDerivAt.comp _ reg.hasFDerivAt).fderiv]
    exact Aug.physical_norm _
  have bound (j : Fin 3) :
      ‖directional e (some j) (u F d) x‖ ≤ C + K*M := by
    unfold directional u
    cases j using Fin.cases with
    | zero =>
      rw [push_longitudinal dh pos.ne' dp]
      exact ((project _).trans (spatial 0)).trans (le_add_of_nonneg_right (mul_nonneg hK hM))
    | succ i =>
      rw [push_transverse dh pos.ne' dp, push_time dh pos.ne' dp, smul_smul]
      apply (norm_sub_le _ _).trans
      refine add_le_add ((project _).trans (spatial i.succ)) ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (ratio i) ((project _).trans temporal) (norm_nonneg _) hK
  unfold spatialGradSize
  calc
    _ ≤ ∑ _j : Fin 3, (C + K*M) := Finset.sum_le_sum (fun j _ => bound j)
    _ = _ := by simp [mul_add]

/-- In a tail the germ of the projected state is constant. -/
theorem tail_gradient {x : Space 2} (hd : ContDiff ℝ ∞ d) (pos : 0 < lapse d x)
    (hx : time 2 (toTilt d x) ∈ Ioo 0 S)
    (he : ∃ a, (Aug.physical ∘ F) =ᶠ[𝓝[{z | time 2 z ∈ Ico 0 S}] (toTilt d x)] fun _ => a) :
    spatialGradSize (u F d) x = 0 := by
  obtain ⟨a,he⟩ := he
  have he' : (Aug.physical ∘ F) =ᶠ[𝓝 (toTilt d x)] fun _ => a :=
    (nhdsWithin_eq_nhds.mpr ((time 2).continuous.continuousAt.preimage_mem_nhds
      (Ico_mem_nhds hx.1 hx.2))) ▸ he
  have h : u F d =ᶠ[𝓝 x] fun _ => a :=
    (tilt_contDiffAt hd.contDiffAt pos.ne').continuousAt.eventually he'
  simp [spatialGradSize,directional,h.fderiv_eq]

end CoordinateChange

/-- Uniformity in the clock is explicit. Neither its initial datum nor
its terminal time is fixed when the gradient constant is chosen. -/
theorem projected_exterior [FiniteDimensional ℝ E] (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) {ℓ : V E →L[ℝ] ℝ}
    (g : GraphSetup (JA A D (w x₀)) (JD D) (JΩ D B Ω) (FullShear.Aug.lift ∘ f) w x₀ ℓ)
    {H : Set (V E)} (compact : IsCompact H) (safe : H ⊆ JΩ D B Ω)
    (L Dext : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J χ d S F N τ ξ ρ r outer},
      Native A D (w x₀) f J χ d g.ref.width H S F →
      GraphApproximation g per_pos N τ ξ ρ r Dext outer S F →
      ContDiff ℝ ∞ χ → ContDiff ℝ ∞ d → (∀ x, 0 < lapse d x) →
      (∀ x : Space 2, |longitudinal 2 x| ≤ L → time 2 x ∈ Ico 0 S →
        ∀ j, χ (longitudinal 2 x - time 2 x * speed (w x₀) j) = 1) →
      (∀ x, time 2 x ∈ Ico 0 S → L < |longitudinal 2 x| →
        ∃ a, (FullShear.Aug.physical ∘ F) =ᶠ[𝓝[{z | time 2 z ∈ Ico 0 S}] x] fun _ => a) →
      ∀ p, time 2 (toTilt d p) ∈ Ioo (Plane.T w x₀ - τ) S →
        2*r < |longitudinal 2 p - g.ref.track (Plane.T w x₀) 0| →
        spatialGradSize (u F d) p ≤ C := by
  have aug := FullShear.Aug.symmetric sys dCoeff kCoeff (P (w x₀)) (P_symm _)
  have plane := FullShear.Aug.profile sys prof dCoeff kCoeff (P (w x₀)) (P_sep _)
  obtain ⟨C,hC,slice⟩ := slab_bound plane g (show 0 < max L 1 from zero_lt_one.trans_le (le_max_right _ _)) Dext
  obtain ⟨M,hM,row⟩ := time_bound aug compact safe hC
  obtain ⟨K,hK,ratio⟩ := ratio_bound compact safe
  have posC : 0 < 3 * (C + K*M) + 1 := by positivity
  refine ⟨_,posC,?_⟩
  intro J χ d S F N τ ξ ρ r outer n G hc hd pos core far p hp sep
  let q := toTilt d p
  have hq : time 2 q ∈ Ioo 0 S := ⟨G.hs.trans hp.1,hp.2⟩
  have hh := Ioo_subset_Ico_self hq
  by_cases hx : |longitudinal 2 q| ≤ L
  · have outside : 2*r < |longitudinal 2 q - g.ref.track (Plane.T w x₀) 0| := by
      simpa only [q,longitudinal_tilt] using sep
    have spatial := slice G q hp (hx.trans (le_max_left _ _)) outside
    have temporal := row (n.states q hh) (n.interior q hq).2 spatial
    refine (push_gradient hK hM hd (pos p) ((n.interior q hq).1.differentiableAt le_rfl)
      spatial temporal ?_).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨hl,hk⟩ := readout (FullShear.Aug.passive_continuous n.continuous)
      (FullShear.Aug.clock_transport n.interior)
      (FullShear.Aug.passive_initial n.positive hc hd n.trace n.continuous)
      hh (core q hx hh)
    have hratio := ratio _ (n.states q hh)
    change 1 + dCoeff (FullShear.Aug.passive (F q)) = lapse d q at hl
    change kCoeff (FullShear.Aug.passive (F q)) = slope d q at hk
    rw [hl,hk,show lapse d q = lapse d p from lapse_tilt _ _] at hratio
    exact hratio
  · rw [tail_gradient hd (pos p) hq (far q hh (not_le.mp hx))]
    exact posC.le

/-- A label interval reaching one quarter of the reference radius covers
the fixed core. Failure of coverage places the point in the exterior. -/
theorem far_of_no_label {ℓ : E →L[ℝ] ℝ} {g : GraphSetup A D Ω f w x₀ ℓ}
    {N : ℕ} {τ ξ ρ r Dext S : ℝ} {outer : Set E} {F : Space 2 → E}
    (G : GraphApproximation g per_pos N τ ξ ρ r Dext outer S F)
    {t x R : ℝ} (ht : t ∈ Ioo (Plane.T w x₀ - τ) S)
    (hR : g.ref.r/4 < R) {P₀ : ℝ → ℝ}
    (cont : ContinuousOn P₀ (Icc (-(g.ref.r/4)) (g.ref.r/4)))
    (close : ∀ a ∈ Icc (-(g.ref.r/4)) (g.ref.r/4),
      |P₀ a - g.ref.track t a| ≤ ξ*(g.ref.c/100))
    (outside : ∀ a ∈ Ioo (-R) R, P₀ a ≠ x) :
    2*r < |x - g.ref.track (Plane.T w x₀) 0| := by
  have hr := G.hd
  have order : -(g.ref.r/4) ≤ g.ref.r/4 := by linarith only [g.ref.width]
  obtain ⟨lo,hi⟩ := G.sep t ⟨ht.1.le,ht.2.le.trans G.htb⟩
  have hlo := (abs_le.mp ((close _ (left_mem_Icc.mpr order)).trans G.close)).2
  have hhi := (abs_le.mp ((close _ (right_mem_Icc.mpr order)).trans G.close)).1
  by_contra! near
  obtain ⟨left,right⟩ := abs_le.mp near
  have mem : x ∈ Icc (P₀ (-(g.ref.r/4))) (P₀ (g.ref.r/4)) :=
    ⟨by linarith only [left,lo,hlo,hr], by linarith only [right,hi,hhi,hr]⟩
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc order cont mem
  exact outside a ⟨(neg_lt_neg hR).trans_le ha.1,ha.2.trans_lt hR⟩ eq

/-- The exterior bound applied to the family produced from one frame. -/
theorem FrameData.exterior [FiniteDimensional ℝ E]
    {ℓ : E →L[ℝ] ℝ} {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
    (b : FrameData g N center radius τ) (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : τ < Plane.T w x₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (p : Space 2),
      time 2 (toTilt i.d p) ∈ Ioo (Plane.T w x₀ - τ) c.S →
      2*b.d < |longitudinal 2 p - g.ref.track (Plane.T w x₀) 0| →
      spatialGradSize c.U p ≤ C := by
  obtain ⟨C,hC,bound⟩ := projected_exterior sys prof g b.comp b.safe b.L b.Dext
  refine ⟨C,hC,?_⟩
  intro δ J i c p ht hx
  exact bound c.source c.graph b.win.smooth i.smooth c.physical.forward
    (fun x hl hs => b.win.near x hl ⟨hs.1,by linarith only [hs.2,c.cap_time.2,hτ]⟩)
    c.flat_tail p ht hx

end
end Cusp.FullClock

#print axioms Cusp.FullClock.projected_exterior
#print axioms Cusp.FullClock.far_of_no_label
#print axioms Cusp.FullClock.FrameData.exterior
