import PlaneCusp
import RegularStrip
import SampleIndex

/-!
# From regular physical solutions to a cusp

The order of the norm and the size of the perturbation must be fixed
before the solution is chosen. A compact neighborhood of the reference
jets determines a single family of comparisons. The entrance and both
side intervals select their charts from that family after the solution
is given.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable [CompleteSpace D]

set_option maxHeartbeats 16000000 in
theorem UniformTest.regular_cusp
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (laws : SymbolLaws b S A K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref) (σ L₀ : ℝ),
    0 < σ ∧ σ ≤ ref.r ∧ 0 < L₀ ∧
    ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r)
      (τ : ℝ), 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let C := ref.corridor
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {k : ℕ} (L : ℝ), L₀ ≤ L →
    ∀ (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 → ξ ≤ win.tol →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ field : D → E,
    let F := prefixField θ (e t) t₀ (min T Tmax) field
    (∀ x, θ x ∈ Ioo 0 (min T Tmax) → ContDiffAt ℝ ∞ field x) →
    Reg.ReferenceSlabs ref ax A first second v₁ v₂ τ →
    (∀ v : Ico t₀ (min T Tmax), Reg.ArcAgreement ref ax u₁ u₂ (F v) τ v) →
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
      (run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax F (n+1) K μ n u₁ u₂),
    (∀ v z, θ (run.Y v z) = (v : ℝ)) →
    (∀ s ∈ Ioo t₀ (min T Tmax), ∀ z p, ∃ u, run.slices s u = ax.labelLine s z p) →
    (∀ v, ∀ z ∈ run.center v, ∃ z' p, p ∈ Icc (C.left v) (C.right v) ∧
      X v z' + (p-l (X v z')) • e a = run.Y v z) →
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
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨ref,win,σ₁,h₁,h₁r,step⟩ := u.plane_cusp (I := Entry.ChartIndex ι E D)
    (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l) wave laws hs hnorm hd p hv hadj room
  obtain ⟨σ₂,h₂,_,window⟩ := ref.corridor_time wave
  obtain ⟨L₀,h₀,bound⟩ := ref.bound_tracks wave
  refine ⟨ref,win,min σ₁ σ₂,L₀,lt_min h₁ h₂,(min_le_left _ _).trans h₁r,h₀,?_⟩
  intro lo up ax τ hτ short tstar t₀ Tmax C r ψ X c U₀ span
  letI := ax.finite_of_span span
  have small := short.trans (min_le_left σ₁ σ₂)
  obtain ⟨start,order⟩ := window τ hτ (short.trans (min_le_right _ _))
  obtain ⟨N₀,est⟩ := step ax τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN k L hL pre aux first second cut join
  obtain ⟨dom,η,he,margin⟩ := Entry.JetDomain.exists_near u laws ref wave L
  obtain ⟨d₂,hd₂,budget⟩ := Reg.regular_strip u laws p ref wave ax first second join dom he
    margin (h₀.trans_le hL) (fun s ht a ha => (bound s ht a ha).trans hL)
    hτ (small.trans h₁r) start order
  let pair := dom.family u ax U₀ L pre.sys.order
  by_cases ne : Nonempty (Entry.Sample e t a y b l A U₀ N L dom)
  · obtain ⟨idx,surj⟩ := Entry.Sample.enumerate ne
    obtain ⟨ρ,d₁,hρ,hρc,hd₁,applyStep⟩ :=
      est N hN (pair.reindex idx) pre aux first second cut join
    have hδ := lt_min hd₁ hd₂
    refine ⟨ρ,min d₁ d₂,hρ,hρc,hδ,?_⟩
    intro T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol mass field F smooth data agree
    have init₁ := mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) 2)
    have init₂ := mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
      ((mul_le_of_le_one_left hδ.le hx').trans (min_le_right _ _)) 2)
    have tests (v : Ico t₀ (min T Tmax)) :=
      (budget u₁ v₁ u₂ v₂ sol init₂ data (F v) v (lt_min_iff.mp v.property.2).2.le
        (agree v)).reindex surj
    intro Z inst μ run
    exact applyStep T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol init₁ field span smooth tests run
  · -- Without samples the hypotheses cannot hold even at the entrance.
    refine ⟨c/50,d₂,div_pos ref.positive (by norm_num),le_rfl,hd₂,?_⟩
    intro T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol mass field F smooth data agree
    have init := mass.trans (pow_le_pow_left₀ (mul_nonneg hx hd₂.le)
      (mul_le_of_le_one_left hd₂.le hx') 2)
    have late : t₀ < Tmax := by
      change tstar-τ < tstar+τ
      linarith only [hτ]
    let v : Ico t₀ (min T Tmax) := ⟨t₀,le_rfl,lt_min hT late⟩
    have charts := budget u₁ v₁ u₂ v₂ sol init data (F v) v late.le (agree v)
    obtain ⟨_,_,_,cover,_⟩ := charts.entry
    obtain ⟨i,_⟩ := cover (Classical.choice ax.nonempty) (mem_univ _)
    exact (ne ⟨i⟩).elim

end
end Cusp.StripNorm
