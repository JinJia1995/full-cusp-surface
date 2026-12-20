import LowMatch

/-!
# Realizing graph coefficients in a common family

The multiplier uses the same family along both coordinate lines. Only
the three coefficient fields have to agree near the graph point. The
choice of a parameter realizing them need not itself be continuous.
-/

namespace Cusp.StripNorm
open Frame Set
open scoped Topology
noncomputable section

variable {ι E T : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace T]

structure MetricLift (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (f : Coercive.Family T E) (u : Q ι E) : Prop where
  near : ∀ᶠ z in 𝓝 u, ∃ k : T, f.A k = S z ∧ f.M k = (b.coeff z).M ∧
    f.R k = (b.coeff z).R

namespace MetricLift

variable {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {f : Coercive.Family T E} {u : Q ι E}

/-- The value at the center supplies a default at every point where
the coefficient triple does not occur in the family. -/
def pick (h : MetricLift b S f u) (z : Q ι E) : T := by
  classical
  exact if hz : ∃ k : T, f.A k = S z ∧ f.M k = (b.coeff z).M ∧ f.R k = (b.coeff z).R
    then hz.choose else h.near.self_of_nhds.choose

theorem realizes (h : MetricLift b S f u) :
    ∀ᶠ z in 𝓝 u, f.A (h.pick z) = S z ∧ f.M (h.pick z) = (b.coeff z).M ∧
      f.R (h.pick z) = (b.coeff z).R := by
  filter_upwards [h.near] with z hz
  rw [pick, dif_pos hz]
  exact hz.choose_spec

variable {K U : Set (Q ι E)}

theorem of_restriction {g : Coercive.Family K E} (hu : u ∈ interior K)
    (hA : ∀ z : K, g.A z = S z) (hM : ∀ z : K, g.M z = (b.coeff z).M)
    (hR : ∀ z : K, g.R z = (b.coeff z).R) :
    MetricLift b S g u := by
  refine ⟨?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hu] with z hz
  exact ⟨⟨z,hz⟩, hA ⟨z,hz⟩, hM ⟨z,hz⟩, hR ⟨z,hz⟩⟩

/-- Restrict to the compact region used for the normal inverse. Its
simple kernel identifies the polarization. The symmetry and positivity
assumptions below concern the actual energy form S. -/
def restriction (p : NormalRows.Region b K U) (hS : ContinuousOn S K)
    (hp : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < S z v v)
    (hs : ∀ z ∈ K, ∀ v w, S z v w = S z w v)
    (ha : ∀ z ∈ K, ∀ v w, S z ((b.coeff z).M v) w = S z v ((b.coeff z).M w)) :
    Coercive.Family K E where
  A z := S z
  M z := (b.coeff z).M
  R z := (b.coeff z).R
  contA := continuousOn_iff_continuous_restrict.mp hS
  contM := by
    have hc : ContinuousOn (fun z => (b.coeff z).M) K :=
      fun z hz => (p.smooth z (p.inside hz)).smooth.M.continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp hc
  contR := by
    have hc : ContinuousOn (fun z => (b.coeff z).R) K :=
      fun z hz => (p.smooth z (p.inside hz)).smooth.R.continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp hc
  pos z := hp z z.property
  symm z := hs z z.property
  adjoint z := ha z z.property
  nonzero z := by
    intro hz
    have hn := (p.simple z z.property).choose_spec.normalized
    exact zero_ne_one ((map_zero b.ℓ).symm.trans ((congrArg b.ℓ hz).symm.trans hn))
  null z := (p.simple z z.property).choose_spec.annihilates
  simple z v hv := by
    have hn := (p.simple z z.property).choose_spec
    have hk : v ∈ Submodule.span ℝ ({b.R (Normal.Symbols.uk z)} : Set E) := by
      rw [← hn.kernel, LinearMap.mem_ker]
      exact hv
    obtain ⟨a,ha'⟩ := Submodule.mem_span_singleton.mp hk
    exact ⟨a,ha'.symm⟩

theorem of_region (p : NormalRows.Region b K U) (hS : ContinuousOn S K)
    (hp : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < S z v v)
    (hs : ∀ z ∈ K, ∀ v w, S z v w = S z w v)
    (ha : ∀ z ∈ K, ∀ v w, S z ((b.coeff z).M v) w = S z v ((b.coeff z).M w))
    (hu : u ∈ interior K) :
    MetricLift b S (restriction p hS hp hs ha) u :=
  of_restriction hu (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end MetricLift
end
end Cusp.StripNorm
