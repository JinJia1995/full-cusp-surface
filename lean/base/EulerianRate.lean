import PhysicalCusp
import CubicDistance
import CuspScale

/-!
# Longitudinal gradient bounds in physical distance

On a fiber through a contact label, the spacing is comparable to the
remaining time plus the squared distance in labels. Integrating the
spacing gives the distance between the two physical positions at the
same time. This converts the gradient estimate to physical coordinates.
-/
namespace Cusp.StripNorm
open Set Frame Chain FromGraph Normal SimpleWave Strip
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {U₀ : E} {t₀ T Tmax ξ : ℝ} {n : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}
  {field : D → E} {J : ℝ → Icc lo up → ℝ} {G P : Icc lo up → ℝ}

/-- The same constants apply at all times and on every contact fiber.
The distance is measured from the current position of its contact label. -/
def EulerianRate (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    (field : D → E) {stop : ℝ}
    (g : Ico t₀ stop → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (T : ℝ) (G : Icc lo up → ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ z, G z = 0 →
    ∀ v : Ico t₀ stop, ∀ p ∈ Icc (-win.r) win.r,
    let z' := ax.withLabel z p
    let ρ := |p-z.val ax.k|
    let τ := T-(v : ℝ)
    let x := |(g v).φ (ax.point v z') - (g v).φ (ax.point v z)|
    let D₁ := ‖directional e a field (graphMap e a l (g v).φ (ax.point v z'))‖
    let α := win.m/2/2
    let β := (win.M+win.m/2)/2
    α/3*ρ^3 + ref.c*τ*ρ ≤ x ∧ x ≤ β/3*ρ^3 + ((1+1/20)*ref.c)*τ*ρ ∧
    m ≤ (τ+x^((2:ℝ)/3))*D₁ ∧ (τ+x^((2:ℝ)/3))*D₁ ≤ M

set_option maxHeartbeats 3500000 in
theorem Realizes.eulerian_rate (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v))
    (agree : ∀ v : Ico t₀ (min T Tmax), graphJ (g v).q ax.point v = J v)
    (late : T < Tmax) (proj : 0 < ‖b.ℓ‖)
    (shape : Longitudinal ax win ξ G P)
    (along : AlongLabels ax (fun _ => field) h g J G P ref.c) :
    EulerianRate ax win field g T G := by
  let α := win.m/2/2
  let β := (win.M+win.m/2)/2
  let d := (1+1/20)*ref.c
  have hα : 0 < α := half_pos (half_pos win.lower)
  have hβ : 0 < β := half_pos (add_pos win.upper (half_pos win.lower))
  have hd : 0 < d := mul_pos (by norm_num) ref.positive
  obtain ⟨rates,B,hB,products⟩ := along
  obtain ⟨m,M,hm,hM,scale⟩ :=
    cusp_scale hα hβ ref.positive hd (one_div_pos.mpr proj) hB
  refine ⟨m,M,hm,hM,?_⟩
  intro z zero v p hp
  let u := z.val ax.k
  let τ := T-(v : ℝ)
  let φ := fun q => (g v).φ (ax.labelLine v z q)
  have hv : (v : ℝ) ∈ Ico t₀ T :=
    ⟨v.property.1, v.property.2.trans_eq (min_eq_left late.le)⟩
  have hτ : 0 < τ := sub_pos.mpr hv.2
  have inc : Icc (-win.r) win.r ⊆ Icc (-ref.r) ref.r :=
    Icc_subset_Icc (neg_le_neg win.small.le) win.small.le
  obtain ⟨inside,_,bounds⟩ := shape z zero
  have hu : u ∈ Icc (-win.r) win.r := abs_le.mp inside.le
  have slope (q : ℝ) (hq : q ∈ Icc (-win.r) win.r) :
      ∃ j : ℝ, HasDerivAt φ j q ∧ α*(q-u)^2+ref.c*τ ≤ j ∧ j ≤ β*(q-u)^2+d*τ := by
    obtain ⟨lower,upper,_⟩ := bounds q hq
    obtain ⟨slow,fast⟩ := rates v hv (ax.withLabel z q)
    refine ⟨J v (ax.withLabel z q),?_,(add_le_add lower le_rfl).trans slow,
      fast.trans (add_le_add upper le_rfl)⟩
    rw [← agree v,graphJ,ax.point_withLabel v z (inc hq)]
    exact (g v).fiber_position_deriv ⟨v.property.1,(ok v).stop.ge⟩ z (inc hq)
  have distance := cubic_distance hu slope p hp hα.le (mul_pos ref.positive hτ).le
  have here : φ p = (g v).φ (ax.point v (ax.withLabel z p)) := by
    rw [ax.point_withLabel v z (inc hp)]
  have center : φ u = (g v).φ (ax.point v z) := by
    have line := ax.point_withLabel v z (ax.label_mem z)
    rw [ax.withLabel_self] at line
    exact congrArg (g v).φ line.symm
  rw [here,center] at distance
  refine ⟨distance.1,distance.2,?_⟩
  obtain ⟨lower,upper,_⟩ := bounds p hp
  obtain ⟨dn,up⟩ := (products (ax.withLabel z p)).2.1 v
  refine scale |p-u| τ _ _ (abs_nonneg _) hτ (abs_nonneg _) (norm_nonneg _)
    distance.1 distance.2 ?_ ?_
  · rw [sq_abs]
    exact dn.trans (mul_le_mul_of_nonneg_right (add_le_add upper le_rfl) (norm_nonneg _))
  · rw [sq_abs]
    exact (mul_le_mul_of_nonneg_right (add_le_add lower le_rfl) (norm_nonneg _)).trans up

end
end Cusp.StripNorm
