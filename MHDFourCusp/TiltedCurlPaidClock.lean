import MHDFourCusp.TiltedCurlPaidPlan
import MHDFourCusp.TiltedLowerClockScale

/-!
# Amplitude of the normal clock commutators

For the prescribed lapse 1 + εψ the differentiated slope has a
uniform factor ε on a fixed compact set. The clock estimate for
operator rows already contains this bound. Recover its scalar
coefficient by testing on a single nonzero operator.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

private theorem scalar_jet_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E) (hL : L ≠ 0) (l : Point → ℝ) {x : Point}
    (hl : ContDiffAt ℝ ∞ l x) (β : Word) :
    |jet β l x| ≤ ‖jet β (clockScalar (F := E) l) x‖ := by
  let M : ℝ →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E)
  have hjet : jet β (clockScalar (F := E) l) x = jet β l x • ContinuousLinearMap.id ℝ E :=
    jet_linear (F := E →L[ℝ] E) hl M β
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hL)
  have h := (jet β (clockScalar (F := E) l) x).le_opNorm L
  rw [hjet, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    norm_smul, Real.norm_eq_abs] at h
  rw [hjet]
  exact h

private theorem clock_scalar_lower (l : Point → ℝ) {x : Point}
    (hl : ContDiffAt ℝ ∞ l x) (β : Word) :
    |jet β l x| ≤ ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows) l) x‖ := by
  let E := Grad Q →L[ℝ] Rows
  let j := (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp (Frame.G (Fin 2) State)
  let L : E := (j.comp (ContinuousLinearMap.proj none : Grad Q →L[ℝ] Q)).smulRight
    ((1,0,0) : Rows)
  have hL : L ≠ 0 := by
    intro h
    let G : Grad Q := fun _ => (0,(1,0),0)
    have hG := congrArg (fun u : E => (u G).1) h
    change (1:ℝ) * 1 = 0 at hG
    norm_num at hG
  exact scalar_jet_le L hL l hl β

/-- One constant for the entire profile family, time coordinate, box and N.
Its choice is independent of ε, the least spacing and the MHD solution. -/
theorem normal_curl_clock_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles)
    (N : ℕ) (hN : 0 < N) {K : Set Point} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ, Ξ.Mem ψ → ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ K, -(1/2 : ℝ) ≤ ε * ψ x →
        normalClockSize t (lowerLapse ψ ε) N x ≤ ε * C := by
  obtain ⟨B,hB,hb⟩ := entrance_positive_clock_family t Ξ N hK
  let I := Hierarchy.positive N
  refine ⟨2 * I.card * B,by positivity,?_⟩
  intro ψ hmem ε he he₁ x hx hh
  let g := lowerLapse ψ ε
  let a := fun y i => t y * D (dy i) g y
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_const.add (contDiffAt_const.mul hmem.smooth.contDiffAt)
  have hn : g x ≠ 0 := by unfold g lowerLapse; linarith only [hh]
  have hi (i : Axis) (β : Word) (hβ : β ∈ I) :
      |jet β (entranceClockSlope t g i) x| ≤ ε * B := by
    have hlen : 0 < β.length ∧ β.length ≤ N := by
      rcases Finset.mem_union.mp hβ with h | h
      · exact normal_curl_lower_lengths N β h
      · exact normal_curl_top_lengths hN β h
    let l := entranceClockSlope t g i
    have hl := normal_curl_slope_smooth t hg hn i
    let k := fun y => clockWeight (g y) (a y) (some (some i))
    have hk : k = fun y => -(l y) := by
      funext y
      simp only [k,a,l,clockWeight,entranceClockSlope,div_eq_mul_inv,mul_comm]
    have hs : ContDiffAt ℝ ∞ k x := by rw [hk]; exact hl.neg
    have hj : jet β k x = -jet β l x := by
      rw [hk]
      exact jet_linear hl (-ContinuousLinearMap.id ℝ ℝ) β
    have h₁ := (clock_scalar_lower k hs β).trans
      (hb ψ hmem ε he he₁ x hx hh (some (some i)) β hlen.1 hlen.2)
    rwa [hj,abs_neg] at h₁
  have hsum (i : Axis) :
      (∑ β ∈ I, |jet β (entranceClockSlope t g i) x|) ≤ I.card * (ε * B) :=
    (Finset.sum_le_sum (hi i)).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  unfold normalClockSize
  rw [Fin.sum_univ_two]
  exact (add_le_add (hsum 0) (hsum 1)).trans_eq (by ring)

theorem normal_curl_clock_amplitude (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (N : ℕ) (hN : 0 < N) {K : Set Point} (hK : IsCompact K) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ K, -(1/2 : ℝ) ≤ ε * ψ x →
        normalClockSize t (lowerLapse ψ ε) N x ≤ ε * C := by
  obtain ⟨C,hC,h⟩ := normal_curl_clock_family t (.fixed ψ hψ) N hN hK
  exact ⟨C,hC,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

/-- Vanishing time derivative gives the inverse-clock identity along
the entire time line, without a separate periodicity assumption. -/
theorem normal_curl_lapse_germs (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (ε : ℝ) (x : Point) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0)
    (hn : -(1/2 : ℝ) ≤ ε * ψ x) :
    let g := lowerLapse ψ ε
    ContDiffAt ℝ ∞ g x ∧ DifferentiableAt ℝ g (clockChange t dt g x) ∧
      (∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z) ∧
      (∀ᶠ z in 𝓝 x, D dt g z = 0) ∧ (∀ᶠ z in 𝓝 x, D db g z = 0) := by
  intro g
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul hψ)
  have hz : g x ≠ 0 := by unfold g lowerLapse; linarith only [hn]
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdt (z : Point) : D dt g z = 0 := by
    rw [lowerLapse_derivative ψ ε z _ (hψ.differentiable (by simp) z), h₀, mul_zero]
  have hdb (z : Point) : D db g z = 0 := by
    rw [lowerLapse_derivative ψ ε z _ (hψ.differentiable (by simp) z), hb₀, mul_zero]
  refine ⟨hg.contDiffAt,hd _,?_,Eventually.of_forall hdt,Eventually.of_forall hdb⟩
  filter_upwards [hg.continuous.continuousAt.eventually_ne hz] with z h
  refine ⟨h,?_⟩
  let L := fun s : ℝ => z + s • dt
  have hL (s : ℝ) : HasDerivAt L dt s := by
    simpa only [L, one_smul] using (((hasDerivAt_id' s).smul_const dt).const_add z)
  have hline (s : ℝ) : HasDerivAt (g ∘ L) 0 s := by
    rw [← hdt (L s)]
    exact (hd (L s)).hasFDerivAt.comp_hasDerivAt s (hL s)
  have hh := is_const_of_deriv_eq_zero (fun s => (hline s).differentiableAt)
    (fun s => (hline s).deriv) (t z * (g z - 1)) 0
  simpa only [L,Function.comp_apply,zero_smul,add_zero,clockChange] using hh

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.normal_curl_clock_family
