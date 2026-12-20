import LowerRows
import FirstRange
import GeoFormCost
import GraphFirstSize

/-!
# Common coefficient bounds for the lower order equations

Only the material derivative of the symmetrizer requires a new derivative
bound. Its coefficients and the norm of the differential of the symmetrizer
are bounded on the compact set of graph values. The resulting constant is
chosen before the graph and the point on it.
-/
namespace Cusp.StripNorm
open Column Frame Chain
open scoped ContDiff

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lower_material {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Coeff ι E} {f : Dir ι → F} {s d r : ℝ}
    (hs : |c.σ| ≤ s) (hd : ∀ i, |c.d i| ≤ d) (hf : ∀ n, ‖f n‖ ≤ r) :
    ‖c.D₀ f‖ ≤ r + s * r + ∑ _i : ι, d * r := by
  have hm {x l : ℝ} (h : |x| ≤ l) (n : Dir ι) : ‖x • f n‖ ≤ l * r := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h (hf n) (norm_nonneg _) ((abs_nonneg _).trans h)
  unfold Coeff.D₀ Coeff.along
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hf .t) (hm hs .a)))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hm (hd i) (.y i))))

theorem lower_first_bound {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set X} {A : X → F}
    (hk : IsCompact K) (h : ∀ z ∈ K, ContDiffAt ℝ 1 A z) (B : ℝ) :
    ∃ m r : ℝ, ∀ z ∈ K, ‖A z‖ ≤ m ∧ derivativeNorm A z * B ≤ r := by
  have hA : ContinuousOn A K := fun z hz => (h z hz).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun z => derivativeNorm A z * B) K := fun z hz =>
    ((derivativeNorm_continuous (h z hz)).mul continuousAt_const).continuousWithinAt
  obtain ⟨m,hm⟩ := hk.exists_bound_of_continuousOn hA
  obtain ⟨r,hr⟩ := hk.bddAbove_image hD
  exact ⟨m,r,fun z hz => ⟨hm z hz,hr ⟨z,hz,rfl⟩⟩⟩

variable [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem lower_range (e : κ → D) (t a : κ) (y : ι → κ)
    (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (B₁ : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (q : D → Q ι E), ContDiff ℝ ∞ q → ∀ x, q x ∈ K →
      (∀ i, ‖directional e i q x‖ ≤ B₁) →
      LowerBounds (b.coeff (q x)) (S (q x))
        ((b.coeff (q x)).D₀ (fun n => deriv (lineSymm e t a y S q x n) 0))
        (lineChange e t a y b q x) L := by
  obtain ⟨p,hp⟩ := FirstRange.entry hk B₁ (fun z => (b.coeff z).P)
    (fun z hz => (hb z hz).smooth.proj)
  obtain ⟨s,hσ⟩ := FirstRange.entry hk B₁ (fun z => (b.coeff z).σ)
    (fun z hz => (hb z hz).smooth.σ)
  obtain ⟨d,hd⟩ := FirstRange.array hk B₁ (fun i z => (b.coeff z).d i)
    (fun i z hz => (hb z hz).smooth.d i)
  obtain ⟨m,r,hS⟩ := lower_first_bound (F := LocalEnergy.Form E) (A := S) hk hs B₁
  let R := r + s * r + ∑ _i : ι, d * r
  obtain ⟨L,hL,hg⟩ := firstRange_exists hk hb B₁ (max (max p d) (max m R))
  obtain ⟨hpd,hmR⟩ := max_le_iff.mp hL
  obtain ⟨hpL,hdL⟩ := max_le_iff.mp hpd
  obtain ⟨hmL,hRL⟩ := max_le_iff.mp hmR
  refine ⟨L,hg.one,?_⟩
  intro q hq x hx hq₁
  have v := hg.at_graph hq hx hq₁ t a y
  have drift (i : ι) : |(b.coeff (q x)).d i| ≤ d := by
    rw [← Real.norm_eq_abs]
    exact (hd i _ hx).1
  refine ⟨⟨v.normal,v.speed,v.slope,v.polar,v.shift,v.transverse,v.dM,v.dC,v.dV⟩,
    hg.one, (hp _ hx).1.trans hpL, fun i => (drift i).trans hdL,
    (hS _ hx).1.trans hmL, ?_⟩
  have speed : |(b.coeff (q x)).σ| ≤ s := by
    rw [← Real.norm_eq_abs]
    exact (hσ _ hx).1
  refine (lower_material (c := b.coeff (q x)) (F := LocalEnergy.Form E) (r := r)
    (f := fun n => deriv (lineSymm e t a y S q x n) 0) speed drift ?_).trans hRL
  intro n
  exact (geoForm_line (F := S) (hs _ hx) hq hq₁ (direction t a y n)).trans (hS _ hx).2

end Cusp.StripNorm
