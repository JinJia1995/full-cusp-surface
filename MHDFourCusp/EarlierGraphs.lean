import MHDFourCusp.Localization
import MHDFourCusp.PreContact

/-!
# Quantitative exclusion below the common graph

The graph has slope at most 1/2 and width r/ε around each center. The
speed bound first puts any possible late ray at bounded distance from
the center. The exact height of the graph then rules it out. We apply
this argument simultaneously to all four families, allowing the
expansions to hold only at points of the available regular development.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization
open Set Filter Topology
noncomputable section

namespace Profile

variable {d : Profile} {S : Set ℝ} {η K D δ L r : ℝ}

/-- The input to the graph comparison is a single strip and the index of
its plateau. The other plateaus are not required to be at the same time. -/
def Exclusion (d : Profile) (S : Set ℝ) (D δ r L ε : ℝ) : Prop :=
  ∀ (T X₀ : Family → ℝ) (b : ℝ) (R : ℝ → ℝ) (i : Family),
    PlaneRoof.Graph T X₀ b (L/ε) (r/ε) R →
    T i = d.time ε - δ → X₀ i = d.position ε →
    ∀ t a J X, a ∈ S → 0 ≤ t → t ≤ R X →
      d.Spacing D ε t a J → d.Position D ε t a X →
      t ≤ d.time ε - δ ∧ min 1 (d.k*δ/2) * ε ≤ J

theorem below_graph (d : Profile) (hc : IsCompact S) (hv : Convex ℝ S) (hm : d.a₀ ∈ S)
    (hspeed : |d.c| ≤ 7/4) (hD : 0 ≤ D) (hδ : 0 < δ) (hr : 0 < r) (hL : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), d.Exclusion S D δ r L ε := by
  obtain ⟨η,K,h⟩ := d.control hc hv hm
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  let B := |A| + |d.ξ| + L*K + D
  have hK := h.bound
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨e,he,he'⟩ := exists_pos_mul_lt hr (8*B + 2*δ)
  filter_upwards [h.before hD hδ L, self_mem_nhdsWithin,
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with ε hbefore hε hsmall h1
  intro T X₀ b R i hR ht₀ hx₀ t a J X ha ht hx hJ hX
  change 0 < ε at hε
  have hwidth : 8*B + 2*δ ≤ r/ε :=
    (le_div_iff₀ hε).mpr ((mul_le_mul_of_nonneg_left hsmall.le (by positivity)).trans he'.le)
  have haa : |a| ≤ |A| := by
    simpa only [id_eq, Real.norm_eq_abs] using (hA a ha).trans (le_abs_self A)
  have hl := (le_div_iff₀' hε).mp (hx.trans (hR.bounds X).2)
  have hgeom := h.coarse_position ha hD hε h1.le ht hl hX
  have htime : t ≤ T i := by
    apply hR.before i hδ.le hB hwidth hx
    rw [hx₀, ht₀, sub_add_cancel]
    refine hgeom.trans (add_le_add (mul_le_mul_of_nonneg_right hspeed (abs_nonneg _)) ?_)
    unfold B
    linarith only [haa]
  rw [ht₀] at htime
  exact ⟨htime, hbefore t a J ha ht hl htime hJ⟩

end Profile

open Family

/-- A common admissible graph and a common positive coefficient below
all four plateaus of the explicit Cauchy datum. This controls every
available point satisfying the two remainders. Continuation to the entire
graph requires the separate regular continuation criterion. -/
theorem four_plateaus {S : Set ℝ} (hc : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ i, MHD.firstLabel i ∈ S) {B Q : Family → ℝ → ℝ}
    (hB : ∀ i, ContDiff ℝ 1 (B i)) (hQ : ∀ i, ContDiff ℝ 1 (Q i))
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) :
    let d := fun i => fromData MHD.initial_test i (hB i) (hQ i)
    ∃ r γ : ℝ, 0 < r ∧ 0 < γ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ R : ℝ → ℝ,
      PlaneRoof.Graph (fun i => (d i).time ε - δ) (fun i => (d i).position ε)
        (rightFast.τ / 2 / ε) (2 * leftFast.τ / ε) (r/ε) R ∧
      Cauchy.Admissible (fun x _ => R x) ∧
      ∀ i t a J X, a ∈ S → 0 ≤ t → t ≤ R X →
        (d i).Spacing D ε t a J → (d i).Position D ε t a X →
        t ≤ (d i).time ε - δ ∧ γ * ε ≤ J := by
  intro d
  obtain ⟨r,hr,hg⟩ := PlaneRoof.corrected_graph (fun i => (d i).σ) (fun i => (d i).ξ) δ
  have hc' (i : Family) : (d i).c = i.c := MHD.eigenvalue_rest i
  have ht' (i : Family) : (d i).τ = i.τ := rfl
  have hs (i : Family) : |(d i).c| ≤ 7/4 := by
    rw [hc', abs_c, speed]
    have hd : Family.d < 5/2 := by nlinarith [d_sq]
    rcases i.branch_cases with h | h <;> rw [h] <;> linarith
  let C := fun i => min 1 ((d i).k*δ/2)
  have hp (i : Family) : 0 < C i := lt_min one_pos (half_pos (mul_pos (d i).k_pos hδ))
  obtain ⟨i₀,_,hmin⟩ := Finset.univ.exists_min_image C ⟨leftFast, Finset.mem_univ _⟩
  have hL : 0 ≤ 2 * leftFast.τ := (mul_pos two_pos leftFast.τ_pos).le
  have hall := eventually_all.mpr (fun i => (d i).below_graph hc hv (hm i) (hs i) hD hδ hr hL)
  refine ⟨r, C i₀, hr, hp i₀, ?_⟩
  filter_upwards [hg, hall, self_mem_nhdsWithin] with ε hgε hallε hε
  change 0 < ε at hε
  obtain ⟨R,hR,hadm⟩ := hgε
  have hR' : PlaneRoof.Graph (fun i => (d i).time ε - δ) (fun i => (d i).position ε)
      (rightFast.τ / 2 / ε) (2 * leftFast.τ / ε) (r/ε) R := by
    simp only [Profile.position, Profile.time, ht', hc']
    exact hR
  refine ⟨R, hR', hadm, ?_⟩
  intro i t a J X ha ht hx hJ hX
  obtain ⟨htime,hbound⟩ := hallε i _ _ _ R i hR' rfl rfl t a J X ha ht hx hJ hX
  exact ⟨htime, (mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ _)) hε.le).trans hbound⟩

end
end MHDFourCusp.Localization
