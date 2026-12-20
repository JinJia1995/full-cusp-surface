import UniformPointwise
import UniformPath
import FiniteCusp

/-!
# A contact path with uniform physical bounds

Choose a zero of the limiting spacing. Its graph positions on the closed
prefixes give a single path on the half-open lifespan. The same constants
bound the path, its time increments and the physical derivative for every
solution in the prescribed perturbation range.
-/
namespace Cusp.StripNorm
open Set Frame Chain Normal SimpleWave Strip

variable {ι E κ : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ}

def ContactPath (ax : Axes e t a y θ l lo up R) (field : D → E)
    (t₀ T ε m₀ M₀ B Lp : ℝ) : Prop :=
  ∃ z : Icc lo up, ∃ X : ℝ → ℝ,
    (∀ v ∈ Ico t₀ T, |X v| ≤ B) ∧
    (∀ v ∈ Ico t₀ T, ∀ u ∈ Ico t₀ T, |X v-X u| ≤ Lp*|v-u|) ∧
    CuspBounds t₀ T ε m₀ M₀ X (fun v x => directional e a field (ax.labelLine v z x))

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H : ℝ} {A : E → E →L[ℝ] E}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {ref : Reference b f w x₀ K}

set_option maxHeartbeats 1800000 in
theorem UniformTest.contact_path (test : UniformTest b S K M H) (hk : IsCompact K)
    (wave : Datum b A f w x₀) (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref) :
    ∃ ξ₀ ε m₀ M₀ B Lp : ℝ,
    0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ {t₀ T Tmax ξ : ℝ} {r : D → Q ι E} {U₀ : E}
      {field : D → E} {J : ℝ → Icc lo up → ℝ} {G P : Icc lo up → ℝ} {C : Corridor}
      {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
      {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax},
    Ico t₀ (min T Tmax) ⊆ Icc (Plane.T w x₀-ref.r) (Plane.T w x₀+ref.r) →
    ξ ≤ 1 → ξ ≤ ξ₀ → (∀ v : Ico t₀ (min T Tmax), RootRange ax b U₀ C field t₀ v K) →
    (∀ v, Realizes (h v) (g v)) → SameFibers h →
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ),
      (g v).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) s ≤ ξ*(ref.c/100)) →
    FieldLabels ax field C g J → Longitudinal ax win ξ G P →
    AlongLabels ax (fun _ => field) h g J G P ref.c → EulerianRate ax win field g T G →
    T < Tmax → ∀ z, G z = 0 → ContactPath ax field t₀ T ε m₀ M₀ B Lp := by
  classical
  obtain ⟨ξ₀,ε,m₀,M₀,hξ,hε,hm,hM,pointwise⟩ := test.uniform_pointwise hk ax win
  obtain ⟨B,L,path⟩ := ref.uniform_path wave ax
  refine ⟨ξ₀,ε,m₀,M₀,max 1 B,max 1 L,hξ,hε,hm,hM,lt_max_of_lt_left one_pos,
    lt_max_of_lt_left one_pos,?_⟩
  intro t₀ T Tmax ξ r U₀ field J G P C h g times small tiny range ok same low labels shape
    along rates late z zero
  have estimate := pointwise tiny range ok labels shape along rates z zero
  obtain ⟨bounded,lipschitz⟩ := path times small ok same low z
  let X : ℝ → ℝ := fun v => if hv : v ∈ Ico t₀ (min T Tmax) then
    (g ⟨v,hv⟩).φ (ax.point v z) else 0
  let index (v : ℝ) (hv : v ∈ Ico t₀ T) : Ico t₀ (min T Tmax) :=
    ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
  have value (v : ℝ) (hv : v ∈ Ico t₀ T) :
      X v = (g (index v hv)).φ (ax.point v z) := dif_pos (index v hv).property
  refine ⟨z,X,?_,?_,?_⟩
  · intro v hv
    rw [value v hv]
    exact (bounded (index v hv)).trans (le_max_right _ _)
  · intro v hv u hu
    rw [value v hv,value u hu]
    exact (lipschitz (index v hv) (index u hu)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · intro v hv x hx
    rw [value v hv] at hx ⊢
    exact (estimate (index v hv) x hx).2.2

end Cusp.StripNorm
