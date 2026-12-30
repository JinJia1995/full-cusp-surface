import MHDFourCusp.GeneralLateState

/-!
# Physical velocity on the separated ray

The first variation of the actual speed is the genuine nonlinearity
in pressure normalization multiplied by the transported projection.
It is computed at the true physical point marked by the outgoing label.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α event Entrance)
open PlaneFlow (Below)
open PlaneEquations (Point pulled)
open scoped ContDiff

def velocityShift (b : ℝ) (φ : ℝ → State) (i : Family) (a : ℝ) :=
  genuine i (background b) * projection b φ i a

theorem outgoing_velocity {P : Type*} [TopologicalSpace P] [CompactSpace P]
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
        |eigenvalue i (U z) - c (b p) i - ε * velocityShift (b p) (φ p) i (α U i z)| ≤ E*ε^2 := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  obtain ⟨B,hB,late⟩ := outgoing_state hb hc h hf hr hs hk hv hz hK e ha hA ht hl
  obtain ⟨M,ref⟩ := (reference_cost hb hc h hf hs A).exists
  have hg (i) (y) (hy : y ∈ oblique) : ContDiffAt ℝ ∞ (eigenvalue i) y :=
    eigenvalue_smooth i hy
  obtain ⟨C,hC,cost⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => jet_taylor hk hv ho (hg i) M hB)).exists
  refine ⟨C,hC,?_⟩
  filter_upwards [late,Ioo_mem_nhdsGT zero_lt_one] with ε hlate he
  intro p T U bg hp h₀ z hbelow hτ hL i hi
  have hu := hlate p T U bg hp h₀ z hbelow hτ hL i hi
  have hw := (ref i p _ hi).2.2.1
  let w := lift (0,1) (pulled U (X U i)) (z.1,α U i z)
  have hw₀ : w.1 = U z := congrArg U (bg.event_end i hbelow)
  have hh := cost i _ (hK p) w (hw₀.symm ▸ bg.states _ hbelow) _ hw ε he.1 he.2.le hu
  have he₀ := (scalar_le.mp hh).1
  change |eigenvalue i w.1 - eigenvalue i (background (b p)) -
    ε * fderiv ℝ (eigenvalue i) (background (b p))
      (projection (b p) (φ p) i (α U i z) • column i (background (b p)))| ≤ _ at he₀
  rw [hw₀,map_smul,smul_eq_mul,mul_comm (projection _ _ _ _)] at he₀
  exact he₀

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.outgoing_velocity
