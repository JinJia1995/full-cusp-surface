import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extending a coefficient off a compact set

We pull back a Euclidean ball to avoid differentiating the given norm.
A scalar cutoff on this ball is identically one near its center and
identically zero near every point outside the open domain. Compactness
combines finitely many such functions without changing either property.
The resulting extension agrees with the original coefficient as a germ,
which allows differentiation at points of the compact set.
-/
namespace Cusp.Extension
open Filter
open scoped ContDiff Topology

variable {Q Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A cutoff for one neighborhood. The closed Euclidean ball lies inside
the domain, giving strict separation at every point of its complement. -/
theorem local_cutoff {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (h₀ : ∀ u, u ≤ 0 → η u = 0) (h₁ : ∀ u, 1 ≤ u → η u = 1)
    {U : Set Q} {x : Q} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∃ χ : Q → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ y ∈ V, χ =ᶠ[𝓝 y] fun _ => 1) ∧ (∀ y ∉ U, χ =ᶠ[𝓝 y] fun _ => 0) := by
  let L : Q ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ Q)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hV : L.symm ⁻¹' U ∈ 𝓝 (L x) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let b : Q → ℝ := fun y => (r ^ 2 - ‖L y - L x‖ ^ 2) / (r ^ 2 / 2)
  have hsq : ContDiff ℝ ∞ (fun y => ‖L y - L x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (L.contDiff.sub contDiff_const)
  have hb : ContDiff ℝ ∞ b := (contDiff_const.sub hsq).div_const _
  have hpos : 0 < r ^ 2 := pow_pos hr _
  have hx : 1 < b x := by
    simp only [b, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    rw [lt_div_iff₀ (half_pos hpos), one_mul]
    exact half_lt_self hpos
  have hopen : IsOpen {y | 1 < b y} := isOpen_lt continuous_const hb.continuous
  refine ⟨_, hopen.mem_nhds hx, η ∘ b, hη.comp hb, ?_, ?_⟩
  · intro y hy
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact h₁ _ (le_of_lt hz)
  · intro y hy
    have hfar : L y ∉ Metric.closedBall (L x) r := by
      intro h
      have hu : L.symm (L y) ∈ U := hball h
      exact hy (by simpa using hu)
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hfar
    have hneg : b y < 0 := div_neg_of_neg_of_pos
      (sub_neg.mpr (pow_lt_pow_left₀ hfar hr.le (by decide : 2 ≠ 0))) (half_pos hpos)
    have hout : IsOpen {z | b z < 0} := isOpen_lt hb.continuous continuous_const
    filter_upwards [hout.mem_nhds hneg] with z hz
    exact h₀ _ (le_of_lt hz)

/-- Compact induction implements a finite covering. For two pieces, the
product of the two complements vanishes near either piece. -/
theorem compact_cutoff (cut : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧
    (∀ u, u ≤ 0 → η u = 0) ∧ (∀ u, 1 ≤ u → η u = 1))
    {K U : Set Q} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : Q → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) ∧ (∀ x ∉ U, χ =ᶠ[𝓝 x] fun _ => 0) := by
  obtain ⟨η,hη,h₀,h₁⟩ := cut
  refine hK.induction_on (p := fun S => ∃ χ : Q → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1) ∧ (∀ x ∉ U, χ =ᶠ[𝓝 x] fun _ => 0)) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0, contDiff_const, fun _ hx => False.elim hx, fun _ _ => EventuallyEq.rfl⟩
  · rintro S T hST ⟨χ,hχ,hT,hout⟩
    exact ⟨χ,hχ,fun x hx => hT x (hST hx),hout⟩
  · rintro S T ⟨χ,hχ,hS,hχ₀⟩ ⟨ψ,hψ,hT,hψ₀⟩
    refine ⟨fun z => 1 - (1 - χ z) * (1 - ψ z),
      contDiff_const.sub ((contDiff_const.sub hχ).mul (contDiff_const.sub hψ)), ?_, ?_⟩
    · rintro x (hx | hx)
      · filter_upwards [hS x hx] with z hz
        simp [hz]
      · filter_upwards [hT x hx] with z hz
        simp [hz]
    · intro x hx
      filter_upwards [hχ₀ x hx, hψ₀ x hx] with z hz hw
      simp [hz, hw]
  · intro x hx
    obtain ⟨V,hV,hχ⟩ := local_cutoff hη h₀ h₁ (hU.mem_nhds (hKU hx))
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,hχ⟩

/-- The values of f outside U are arbitrary. At each such point the
extended function vanishes throughout an entire neighborhood. -/
theorem extension_given_cutoff (cut : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧
    (∀ u, u ≤ 0 → η u = 0) ∧ (∀ u, 1 ≤ u → η u = 1))
    {K U : Set Q} {f : Q → Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : Q → Y, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hχ,hin,hout⟩ := compact_cutoff cut hK hU hKU
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
      filter_upwards [hout x hx] with y hy
      exact (congrArg (· • f y) hy).trans (zero_smul ℝ (f y))
  · intro x hx
    filter_upwards [hin x hx] with y hy
    exact (congrArg (· • f y) hy).trans (one_smul ℝ (f y))

end Cusp.Extension
