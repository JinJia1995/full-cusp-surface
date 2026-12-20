import RegularCusp
import LocalEvolution
import ContactPath

/-!
# The smooth conclusions on the physical cylinder

The first bound is relative to the plane solution. After the entrance
we use the physical spatial norm relative to a fixed profile. Its bound
can depend on a lower bound for the spacing. The energy estimates for
the graph itself have no such restriction.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Entry Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}


variable {k N : ℕ} {L : ℝ} {ref : Reference b f w x₀ K}

def EarlyControl {R : ℝ} (ax : Axes e t a y θ l lo up R)
    (pre : Reg.Region e t (Axes.origin e t) ax.L E k N L) (U V : D → E) (η : ℝ) : Prop :=
  ∀ s ∈ Icc 0 pre.stop,
    (∀ z, U (Reg.liftCell pre.lo pre.up (Axes.origin e t) ax.L s z) ∈
      Metric.closedBall (V (Reg.liftCell pre.lo pre.up (Axes.origin e t) ax.L s z)) (pre.gap/2)) ∧
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L U V s ≤ η^2

def SliceBound {R : ℝ} (ax : Axes e t a y θ l lo up R)
    (m : Measure (ℝ × Icc lo up)) (base : D → E) (H : Set E)
    (field : D → E) (v B : ℝ) : Prop :=
  (∀ z, field (ax.cylinder v z) ∈ H) ∧
  Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) field base (ax.cylinder v z)) m ∧
  (∫ z, spatialDensity e t (2*sob (n+1)+1) field base (ax.cylinder v z) ∂m) ≤ B

def SmoothResult (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    (S : Q ι E → LocalEnergy.Form E) (A : E → E →L[ℝ] E) (N : ℕ)
    (field : D → E) (τ T ξ ρ : ℝ) : Prop :=
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let C := ref.corridor
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    let F := prefixField θ (e t) t₀ (min T Tmax) field
    (∀ v : Ico t₀ (min T Tmax), RootRange ax b U₀ C field t₀ v K) ∧
    (∀ v : Ico t₀ (min T Tmax), Increasing ax b C field t₀ v) ∧
    (∀ s ∈ Ico t₀ (min T Tmax), ∀ z p, p ∈ Icc (C.left s) (C.right s) →
      (1+c)⁻¹ ≤ branchSlope e a l b field (X s z) p) ∧
    ∃ (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ ax.period t₀ v)
      (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax)
      (J : ℝ → Icc lo up → ℝ),
    (∀ v, OnCorridor C (F v) (h v)) ∧ SameFibers h ∧ (∀ v, Realizes (h v) (g v)) ∧
    FieldLabels ax field C g J ∧
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s ∧
      (g v).energy (Cell.cellVolume lo up) (n+1) N ψ s ≤ ξ/2 ∧
      (g v).low (n+1) ψ s ≤ ξ*(c/100)) ∧
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G P₁ : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      Continuous P₁ ∧ TendstoUniformly (fun v z => (g v).φ (X v z)) P₁ atTop ∧
      (∀ v z, |((g v).φ (X v z) - ψ (X v z)) - (P₁ z - ψ (X T z))| ≤ ξ*(c/100)*(T-v)) ∧
      (∀ z, |P₁ z - ψ (X T z)| ≤ ξ*(c/100)) ∧ Longitudinal ax win ξ G P₁ ∧
      AlongLabels ax (fun _ => field) h g J G P₁ c ∧ EulerianRate ax win field g T G ∧
      PointwiseCusp ax win field g T G ∧
      ∃ z, G z = 0 ∧ Breakdown h g z c ∧
        Tendsto (fun v => ‖directional e a field (graphMap e a l (g v).φ (X v z))‖)
          atTop atTop ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s)

end
end Cusp.StripNorm
