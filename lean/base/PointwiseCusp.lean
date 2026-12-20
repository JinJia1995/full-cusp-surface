import EulerianRate
import FieldLabels
import PhysicalRadius

/-!
# A fixed physical radius about every moving contact point

Compactness keeps all contact labels a positive distance from the ends
of the interval on which the quadratic estimate holds. The lower cubic
bound then gives a physical radius independent of time and of the contact
label. In this interval the projected increment of the field is exactly
the difference of the two labels.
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

def PointwiseCusp (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    (field : D → E) {stop : ℝ}
    (g : Ico t₀ stop → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (T : ℝ) (G : Icc lo up → ℝ) : Prop :=
  ∃ ε m M : ℝ, 0 < ε ∧ 0 < m ∧ 0 < M ∧ ∀ z, G z = 0 →
    ∀ v : Ico t₀ stop, let x₀ := (g v).φ (ax.point v z)
    ∀ x : ℝ, |x-x₀| ≤ ε →
      let Y := ax.labelLine v z
      let ρ := |b.ℓ (field (Y x) - field (Y x₀))|
      let τ := T-(v : ℝ)
      let D₁ := ‖directional e a field (Y x)‖
      let α := win.m/2/2
      let β := (win.M+win.m/2)/2
      α/3*ρ^3 + ref.c*τ*ρ ≤ |x-x₀| ∧ |x-x₀| ≤ β/3*ρ^3 + ((1+1/20)*ref.c)*τ*ρ ∧
      m ≤ (τ+|x-x₀|^((2:ℝ)/3))*D₁ ∧ (τ+|x-x₀|^((2:ℝ)/3))*D₁ ≤ M

set_option maxHeartbeats 4500000 in
theorem Realizes.pointwise_cusp (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    {C : Corridor}
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v)) (cg : Continuous G)
    (labels : FieldLabels ax field C g J)
    (shape : Longitudinal ax win ξ G P) (rates : EulerianRate ax win field g T G) :
    PointwiseCusp ax win field g T G := by
  let A₁ := win.m/2/2/3
  have ha : 0 < A₁ := div_pos (half_pos (half_pos win.lower)) (by norm_num)
  have cu : Continuous (fun z : Icc lo up => z.val ax.k) :=
    (continuous_apply ax.k).comp continuous_subtype_val
  obtain ⟨δ,hd,gap⟩ := contact_radius cg cu (fun z hz => (shape z hz).1)
  obtain ⟨m,M,hm,hM,rate⟩ := rates
  refine ⟨A₁*δ^3,m,M,mul_pos ha (pow_pos hd _),hm,hM,?_⟩
  intro z hz v x₀ x hx
  let u := z.val ax.k
  let Φ := (g v).φ
  let Y := ax.labelLine v z
  let f := Φ ∘ Y
  have time : (v : ℝ) ∈ Icc t₀ (g v).stop := ⟨v.property.1,(ok v).stop.ge⟩
  have extend : Icc (-win.r) win.r ⊆ Icc (-ref.r) ref.r :=
    Icc_subset_Icc (neg_le_neg win.small.le) win.small.le
  have center : f u = x₀ := by
    have here := ax.point_withLabel v z (ax.label_mem z)
    rw [ax.withLabel_self] at here
    exact congrArg Φ here.symm
  have diff (p) (hp : p ∈ Icc (-win.r) win.r) :
      ∃ j : ℝ, HasDerivAt f j p ∧ 0 < j := by
    refine ⟨_,(g v).fiber_position_deriv time z (extend hp),?_⟩
    rw [← ax.point_withLabel v z (extend hp)]
    exact ((g v).eqn v time _).positive
  have low (p) (hp : p ∈ Icc (-win.r) win.r) : A₁*|p-u|^3 ≤ |f p-f u| := by
    have hpos := sub_pos.mpr (lt_min_iff.mp v.property.2).1
    have aux := mul_nonneg (mul_pos ref.positive hpos).le (abs_nonneg (p-u))
    have value : f p = Φ (ax.point v (ax.withLabel z p)) :=
      congrArg Φ (ax.point_withLabel v z (extend hp)).symm
    rw [value,center]
    exact (le_add_of_nonneg_right aux).trans (rate z hz v p hp).1
  obtain ⟨p,hp,eq⟩ := physical_radius hd ha (gap z hz) diff low x (by rwa [center])
  let z' := ax.withLabel z p
  have here : ax.point v z' = Y p := ax.point_withLabel v z (extend hp)
  have pos : (g v).φ (ax.point v z') = x := (congrArg Φ here).trans eq
  have read : l (ax.point v z') = p := (congrArg l here).trans (ax.labelLine_coord v z p).2
  have same : graphMap e a l (g v).φ (ax.point v z') = Y x := by
    rw [graphMap,pos,read,here]
    unfold Y Axes.labelLine
    rw [add_assoc,← add_smul]
    congr 2
    ring
  have label (w : Icc lo up) :
      b.ℓ (field (graphMap e a l (g v).φ (ax.point v w)) - U₀) = l (ax.point v w) :=
    (labels v v ⟨v.property.1,le_rfl⟩ w).1.2.1
  have hereLabel := label z'
  rw [same,read] at hereLabel
  have centerLabel : b.ℓ (field (Y x₀) - U₀) = u :=
    (label z).trans (ax.at_point v z).2
  have changeLabel : b.ℓ (field (Y x) - field (Y x₀)) = p-u := by
    rw [map_sub] at hereLabel centerLabel ⊢
    linarith only [hereLabel,centerLabel]
  have estimate := rate z hz v p hp
  dsimp only at estimate ⊢
  rw [same,pos] at estimate
  rw [changeLabel]
  exact estimate

end
end Cusp.StripNorm
