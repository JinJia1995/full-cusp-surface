import Mathlib.Analysis.InnerProductSpace.Calculus
import ClassicalCusp
import SmoothCusp
import CartesianMeasure

/-!
# Cusp formation in Cartesian coordinates

There are n transverse variables with prescribed positive periods.
The space variable with index zero is longitudinal. The initial
perturbation is supported in a fixed longitudinal interval. We use
the product of Lebesgue measure on the line and volume on the
transverse period cell. The state space has its Euclidean norm.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : Normal.Symbols (Fin n) E}
  {S : Q (Fin n) E → LocalEnergy.Form E} {A : E → E →L[ℝ] E}
  {K W : Set (Q (Fin n) E)} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

/-- Coefficients, plane wave and open state domain. -/
structure Problem (b : Normal.Symbols (Fin n) E) (S : Q (Fin n) E → LocalEnergy.Form E)
    (A : E → E →L[ℝ] E) (K W : Set (Q (Fin n) E)) (f : ℝ → E) (w : ℝ → ℝ)
    (x₀ : ℝ) (Ω : Set E) where
  wave : Datum b A f w x₀
  tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0
  stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y
  laws : SymbolLaws b S A K
  hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z
  pos : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < S z v v
  symm : ∀ z ∈ K, ∀ v w, S z v w = S z w v
  hd : 2 ≤ n+1
  p : NormalRows.Region b K W
  hv : Convex ℝ K
  hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w)
  room : (f x₀, (0,0), 0, 0) ∈ interior K
  ho : IsOpen Ω
  proj : Prod.fst '' K ⊆ Ω
  inside : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ Ω
  B₀ : E → LocalEnergy.Form E
  hB₀ : ∀ z ∈ Ω, ContDiffAt ℝ 1 B₀ z
  pos₀ : ∀ z ∈ Ω, ∀ v, v ≠ 0 → 0 < B₀ z v v
  sym₀ : ∀ z ∈ Ω, ∀ v w, B₀ z v w = B₀ z w v
  hA : ∀ z ∈ Ω, ContDiffAt ℝ ∞ A z
  hD : ∀ i, ∀ z ∈ Ω, ContDiffAt ℝ ∞ (b.D i) z
  adjA : ∀ z ∈ Ω, ∀ v w, B₀ z (A z v) w = B₀ z v (A z w)
  adjD : ∀ i, ∀ z ∈ Ω, ∀ v w, B₀ z (b.D i z v) w = B₀ z v (b.D i z w)

set_option maxHeartbeats 5000000 in
theorem Problem.smooth (p : Problem b S A K W f w x₀ Ω) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref),
    ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    let lo : Point n := lower ref.r
    let up := upper ref.r period
    let ax := axes ref.width period hp
    let m := cylinderVolume ref.width period hp
    let t : Index n := none
    let a : Index n := some 0
    let y := fun i : Fin n => some i.succ
    let θ := time n
    let l := longitudinal n
    Reg.CauchyTheory ax b A Ω m (f ∘ l) →
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ref.r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    let Tmax := tstar+τ
    let c := ref.c
    let g₀ := f ∘ l
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ q₁ q₂ : Point n, q₁ 0 < P-D₀ ∧ P+D₀ < q₂ 0 ∧
      (∀ i, i ≠ 0 → q₂ i-q₁ i = up i-lo i) ∧
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp : ℝ,
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ g : Space n → E, ContDiff ℝ ∞ g →
    (∀ x, θ x = 0 → D₀ ≤ |l x-P| → g x = g₀ x) →
    (∀ i, Function.Periodic g (ax.period i)) →
    Reg.mass e t N q₁ q₂ (Axes.origin e t) (spatial n) g g₀ 0 ≤ (ξ*δ)^2 →
    ∃ (T : ℝ) (V : Space n → E),
      T ∈ Ico (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧ |T-tstar| ≤ ξ/100 ∧
      (∀ x, θ x = 0 → V x = g x) ∧ (∀ i, Function.Periodic V (ax.period i)) ∧
      (∀ x, θ x ∈ Ico 0 T → V x ∈ Ω ∧ ContDiffAt ℝ ∞ V x ∧
        Reg.PhysicalEquation e t a y b A V x) ∧
      Reg.SmoothLifespan ax b A Ω g T V ∧
      SingularPath ax V t₀ T ε m₀ M₀ B Lp ∧
      (∃ z : Icc lo up, ∃ q : ℝ, |q| ≤ B ∧ ∀ G : Space n → E,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), θ x ∈ Ioo t₀ T → G x = V x)) ∧
      ∃ F : Space n → E, (∀ x, θ x ∈ Ioo 0 T → V =ᶠ[𝓝 x] F) ∧
        SmoothResult ax win S A N F τ T ξ ρ := by
  obtain ⟨ref,win,run⟩ :=
    StripNorm.smooth_cusp (e := @e n) (t := none) (a := some 0)
      (y := fun i : Fin n => some i.succ) (θ := time n) (l := longitudinal n)
      p.wave p.tail p.stationary p.laws p.hs p.pos p.symm (contDiff_norm_sq ℝ)
      p.hd p.p p.hv p.hadj p.room Ω p.ho p.proj p.inside p.B₀ p.hB₀ p.pos₀ p.sym₀
      p.hA p.hD p.adjA p.adjD
  refine ⟨ref,win,?_⟩
  intro period hp lo up ax m t a y θ l
  exact run ax (axes_inj ref.width period hp) (axes_span ref.width period hp)
    (cylinderVolume ref.width period hp)

set_option maxHeartbeats 5000000 in
theorem Problem.finite_order (p : Problem b S A K W f w x₀ Ω) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref),
    ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    let lo : Point n := lower ref.r
    let up := upper ref.r period
    let ax := axes ref.width period hp
    let m := cylinderVolume ref.width period hp
    let t : Index n := none
    let a : Index n := some 0
    let y := fun i : Fin n => some i.succ
    let θ := time n
    let l := longitudinal n
    Reg.CauchyTheory ax b A Ω m (f ∘ l) → Reg.ContinuousDependence ax b A m (f ∘ l) Ω →
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ref.r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    let Tmax := tstar+τ
    let c := ref.c
    let g₀ := f ∘ l
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (k : ℕ) (L : ℝ) (pre aux : Reg.Region e t (Axes.origin e t) (spatial n) E k N L)
      (H : Set E), IsCompact H ∧ H ⊆ Ω ∧
      pre.lo 0 < P-D₀ ∧ P+D₀ < pre.up 0 ∧
      (∀ i, i ≠ 0 → pre.up i-pre.lo i = up i-lo i) ∧
      pre.Compatible a y b A ∧ aux.Compatible a y b A ∧
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp : ℝ,
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    let admissible := fun J : List (Index n) → MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up) =>
      SupportedJets ax N pre.lo pre.up P D₀ g₀ J ∧
      (∑ β ∈ Cell.spatialWords t (N+1), ‖J β -
        Reg.smoothJet e pre.lo pre.up (Axes.origin e t) (spatial n) 0 g₀
          (p.wave.smooth.comp l.contDiff) β‖^2) ≤ (ξ*δ)^2
    ∀ g : MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up),
    (∃ J, J [] = g ∧ admissible J) →
    ∃ J, J [] = g ∧ admissible J ∧
    ∃ (T : ℝ) (V : Space n → E),
      T ∈ Ico (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧ |T-tstar| ≤ ξ/100 ∧
      Reg.WeakCell e t N pre.lo pre.up (Axes.origin e t) (spatial n) 0 V J ∧
      (∀ x, θ x ∈ Ico 0 T → V x ∈ H) ∧
      (∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x ∧ Reg.PhysicalEquation e t a y b A V x) ∧
      (∀ x, θ x = 0 → D₀ ≤ |l x-P| → V x = g₀ x) ∧
      SingularPath ax V t₀ T (ε/2) m₀ M₀ B Lp ∧
      (∃ z : Icc lo up, ∃ q : ℝ, |q| ≤ B ∧ ∀ G : Space n → E,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), θ x ∈ Ioo t₀ T → G x = V x)) ∧
      JetDevelopment ax pre aux m g₀ H c P D₀ J T V ∧
      (∀ J' T' V', J' [] = g → JetDevelopment ax pre aux m g₀ H c P D₀ J' T' V' →
        T = T' ∧ ∀ x, θ x ∈ Ico 0 T → V x = V' x) ∧
      ∃ G : Set E, IsOpen G ∧ H ⊆ G ∧ G ⊆ Ω ∧
      ∃ (fᵢ : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (fᵢ i))
        (Tᵢ : ℕ → ℝ) (U F : ℕ → Space n → E),
        (∀ β ∈ Cell.spatialWords t (N+1), Tendsto (fun i =>
          Reg.smoothJet e pre.lo pre.up (Axes.origin e t) (spatial n) 0 (fᵢ i) (sm i) β) atTop (𝓝 (J β))) ∧
        (∀ i x, θ x = 0 → D₀ ≤ |l x-P| → fᵢ i x = g₀ x) ∧
        (∀ i j, Function.Periodic (fᵢ i) (ax.period j)) ∧
        (∀ i, Reg.mass e t N pre.lo pre.up (Axes.origin e t) (spatial n) (fᵢ i) g₀ 0 ≤ (ξ*δ)^2) ∧
        Tendsto Tᵢ atTop (𝓝 T) ∧
        (∀ i, Reg.Segment ax pre (fᵢ i) t₀ (U i) ∧
          Reg.Evolution ax aux b A G t₀ (Tᵢ i) Tmax (U i) (F i) ∧
          SmoothResult ax win S A N (F i) τ (Tᵢ i) ξ ρ) ∧
        Approximation ax aux m g₀ H c Tᵢ fᵢ (fun i => Reg.full θ t₀ (U i) (F i)) ∧
        LimitSolution ax aux m (limitField fᵢ) (fun i => Reg.full θ t₀ (U i) (F i)) T V := by
  obtain ⟨ref,win,run⟩ :=
    StripNorm.classical_cusp (e := @e n) (t := none) (a := some 0)
      (y := fun i : Fin n => some i.succ) (θ := time n) (l := longitudinal n)
      p.wave p.tail p.stationary p.laws p.hs p.pos p.symm (contDiff_norm_sq ℝ)
      p.hd p.p p.hv p.hadj p.room Ω p.ho p.proj p.inside p.B₀ p.hB₀ p.pos₀ p.sym₀
      p.hA p.hD p.adjA p.adjD
  refine ⟨ref,win,?_⟩
  intro period hp lo up ax m t a y θ l
  exact run ax (axes_inj ref.width period hp) (axes_span ref.width period hp)
    (cylinderVolume ref.width period hp)

end
end Cusp.Cartesian
