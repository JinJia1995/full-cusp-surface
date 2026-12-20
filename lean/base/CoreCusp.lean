import CoreContact
import FiberShape
import LabelContact
import LabelGradient
import LabelRates

/-!
# Longitudinal cusps for physical solutions near a plane wave

The radius and the comparison constants for each longitudinal line are
chosen from the plane datum. The same constants work on every line
where a first contact occurs. No conclusion about isolated transverse
minima is needed.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable [CompleteSpace D]

set_option maxHeartbeats 16000000 in
theorem UniformTest.corridor_cusp
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref), ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r)
      (τ : ℝ), 0 < τ → τ ≤ ref.r →
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∀ γ ε : ℝ, 0 < γ → 0 < ε →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 → ξ ≤ win.tol →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ (C : Corridor) (F : Ico t₀ (min T Tmax) → D → E),
    (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    (∀ v : Ico t₀ (min T Tmax), CoreLaw ax b S r A U₀ C (F v) t₀ v) →
    (∀ v : Ico t₀ (min T Tmax),
      PhysicalTests ax w first second u₁ v₁ u₂ v₂ r ψ C (F v) t₀ v γ ε) →
    (∀ v j : Ico t₀ (min T Tmax), (j : ℝ) ≤ v → ∀ x, θ x = (j : ℝ) → F v x = F j x) →
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
      (run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax F (n+1) K μ n u₁ u₂),
    (∀ v z, θ (run.Y v z) = (v : ℝ)) →
    (∀ v, ∀ z ∈ run.center v, ∃ z' p, p ∈ Icc (C.left v) (C.right v) ∧
      X v z' + (p-l (X v z')) • e a = run.Y v z) →
    (∀ v : Ico t₀ (min T Tmax), Increasing ax b C (F v) t₀ v) ∧
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), ∀ z p,
      p ∈ Icc (C.left s) (C.right s) → (1+c)⁻¹ ≤ branchSlope e a l b (F v) (X s z) p) ∧
    ∃ (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ ax.period t₀ v)
      (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax)
      (J : ℝ → Icc lo up → ℝ),
    (∀ v, OnCorridor C (F v) (h v)) ∧ SameFibers h ∧ (∀ v, Realizes (h v) (g v)) ∧
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s ∧
      (g v).energy (Cell.cellVolume lo up) (n+1) N ψ s ≤ ξ/2 ∧
      (g v).low (n+1) ψ s ≤ ξ*(c/100)) ∧
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G P₁ : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      Continuous P₁ ∧ TendstoUniformly (fun v z => (g v).φ (X v z)) P₁ atTop ∧
      (∀ v z, |((g v).φ (X v z) - ψ (X v z)) - (P₁ z - ψ (X T z))| ≤ ξ*(c/100)*(T-v)) ∧
      (∀ z, |P₁ z - ψ (X T z)| ≤ ξ*(c/100)) ∧ Longitudinal ax win ξ G P₁ ∧
      AlongLabels ax F h g J G P₁ c ∧
      ∃ z, G z = 0 ∧ Breakdown h g z c ∧
        Tendsto (fun v => ‖directional e a (F v) (graphMap e a l (g v).φ (X v z))‖)
          atTop atTop ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨ref,step⟩ := u.corridor_contact (I := I) (e := e) (t := t) (a := a) (y := y)
    (θ := θ) (l := l) wave hs hnorm hd p hv hadj room
  obtain ⟨win⟩ := ref.shape_window wave
  refine ⟨ref,win,?_⟩
  intro lo up ax τ hτ hsmall tstar t₀ Tmax r ψ X c U₀
  obtain ⟨N₀,est⟩ := step ax τ hτ hsmall
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w' pre aux first second cut join γ ε hγ hε
  obtain ⟨ρ,δ,hρ,hρc,hδ,applyStep⟩ := est N hN w' pre aux first second cut join γ ε hγ hε
  refine ⟨ρ,δ,hρ,hρc,hδ,?_⟩
  intro T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol mass C F span law tests past Z inst μ run read cover
  obtain ⟨pos,lower,h,g,J,align,same,ok,en,late,time,G,cont,lim,nonneg,z,zero,shock,rate⟩ :=
    applyStep T ξ hT hx hx' u₁ v₁ u₂ v₂ sol mass C F span law tests past run read cover
  letI : NeBot (atTop : Filter (Ico t₀ (min T Tmax))) := shock.nontrivial
  have short : |T-tstar| ≤ ξ/100 := by
    refine time.trans ((div_le_iff₀ ref.positive).mpr ?_)
    change ρ ≤ c/50 at hρc
    have hh := mul_le_mul_of_nonneg_left (show ρ/2 ≤ c/100 by linarith only [hρc]) hx
    linarith only [hh]
  have low (v : Ico t₀ (min T Tmax)) (s) (hs' : s ∈ Icc t₀ (v : ℝ)) := (en v s hs').2.2
  obtain ⟨P₁,pc,pl,err,dev⟩ := Realizes.position_limit ax ok same hT late ref.smooth
    (wave.speed.comp ref.smooth) low
  have jlim : TendstoUniformly (fun v => graphJ (g v).q X v) G atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε' he
    filter_upwards [shock.approach.eventually (Metric.tendstoUniformly_iff.mp lim ε' he)] with v hv
    rw [(en v v ⟨v.property.1,le_rfl⟩).1]
    exact hv
  have shape := Realizes.longitudinal ax wave win rfl ok hT late short hx tiny
    (fun v => low v v ⟨v.property.1,le_rfl⟩) nonneg jlim pl
  have agree (v : Ico t₀ (min T Tmax)) (s) (hs' : s ∈ Icc t₀ (v : ℝ)) := (en v s hs').1
  have small : ξ*(c/100) ≤ c/50 := by
    have hc : 0 < c := ref.positive
    exact (mul_le_of_le_one_left (by positivity) hx').trans (by linarith only [hc])
  have every := Realizes.all_rates ax wave rfl ok agree late
    (fun v s hs' => (low v s hs').trans small) lim
  have grad := Realizes.label_gradient (ax := ax) ok (fun v => (align v).1)
    (planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth))
    (fun v => low v v ⟨v.property.1,le_rfl⟩)
  have along := Realizes.along_labels ok (fun v => (align v).1) agree hT late ref.positive
    shock.projection nonneg pl every grad
  refine ⟨pos,lower,h,g,J,align,same,ok,en,late,time,G,P₁,cont,lim,nonneg,pc,pl,err,dev,shape,along,
    z,zero,shock,?_,rate⟩
  have he : (fun v => (h v).u) = F := funext fun v => (align v).1
  rw [← he]
  exact shock.diverges

end
end Cusp.StripNorm
