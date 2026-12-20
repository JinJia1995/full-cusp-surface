import PlaneContact
import CoreWalls
import CoreFamily

/-!
# First contact from regular physical prefixes and outer comparisons

Both sides of the energy estimate hold with the same small parameter
on every shorter interval. The upper bound on the spacing prevents a
first failure of the physical inverse. Only after this step do we use
the continuation criterion and pass to the common terminal spacing.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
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
theorem UniformTest.corridor_contact
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    ∃ ref : Reference b f w x₀ K, ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r)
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
    ∀ (T : ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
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
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ Breakdown h g z c ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨ref,old⟩ := u.datum_contact (I := I) (e := e) (t := t) (a := a) (y := y)
    (θ := θ) (l := l) wave hs hnorm hd p hv hadj room
  refine ⟨ref,?_⟩
  intro lo up ax τ hτ hsmall tstar t₀ Tmax r ψ X c U₀
  have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ
    (wave.smooth.comp ref.smooth) ref.smooth (wave.speed.comp ref.smooth)
  obtain ⟨N₁,contact⟩ := old ax τ hτ hsmall
  obtain ⟨N₂,estimate⟩ :=
    (UniformTest.reference_estimates.{_,_,0} (I := I) u wave hs hnorm hd p hv hadj ref ax τ hτ hsmall).1
  refine ⟨max N₁ N₂,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w' pre aux first second cut join γ ε hγ hε
  obtain ⟨ρ,d₁,hρ,hρc,h₁,finish⟩ :=
    contact N ((le_max_left _ _).trans hN) w' pre aux first second cut join
  obtain ⟨d₂,h₂,prefixes⟩ :=
    estimate N ((le_max_right _ _).trans hN) w' pre aux first second cut join
  obtain ⟨d₃,h₃,wall⟩ := Reg.wall_budget second join b hγ hε
  let δ := min d₁ (min d₂ d₃)
  have hd' : 0 < δ := lt_min h₁ (lt_min h₂ h₃)
  refine ⟨ρ,δ,hρ,hρc,hd',?_⟩
  intro T ξ hT hx hx' u₁ v₁ u₂ v₂ sol mass C F span law tests past Z inst μ run read cover
  have small (d : ℝ) (hd : δ ≤ d) : (ξ*δ)^2 ≤ (ξ*d)^2 :=
    pow_le_pow_left₀ (mul_nonneg hx hd'.le) (mul_le_mul_of_nonneg_left hd hx) _
  have init₁ := mass.trans (small d₁ (min_le_left _ _))
  have init₂ := mass.trans (small d₂ ((min_le_right _ _).trans (min_le_left _ _)))
  have init₃ := mass.trans (pow_le_pow_left₀ (mul_nonneg hx hd'.le)
    ((mul_le_of_le_one_left hd'.le hx').trans
      ((min_le_right d₁ (min d₂ d₃)).trans (min_le_right _ _))) 2)
  obtain ⟨one,two⟩ := wall U₀ u₁ v₁ u₂ v₂ sol init₃
  have edge (v) := (tests v).boundary one two
  have stop (v : Ico t₀ (min T Tmax)) : (v : ℝ) ≤ Tmax := (lt_min_iff.mp v.property.2).2.le
  have endpt (v : Ico t₀ (min T Tmax)) : (v : ℝ) ∈ Icc t₀ (v : ℝ) := ⟨v.property.1,le_rfl⟩
  have bounds := prefixes ξ hx hx' u₁ v₁ u₂ v₂ sol init₂
  have cap (v) : PrefixBound ax b S r A U₀ C (F v) t₀ v Tmax c := by
    intro s hs' h align g ok
    obtain ⟨entry,sides⟩ := (tests v).matched (law v) hs' align ok
    exact (bounds g entry sides s ⟨hs'.1,ok.stop.ge⟩).2.2
  have pos (v) := (law v).persist span (edge v) hr (stop v) ref.positive (cap v)
  refine ⟨pos,?_,?_⟩
  · intro v s hs'
    exact (law v).gain span (edge v) hr (stop v) (cap v) hs'
      (fun τ hτ => pos v τ ⟨hτ.1,hτ.2.trans hs'.2⟩)
  choose h align using fun v => (law v).invert span (edge v) (endpt v) (pos v)
  have same := corridor_same align past
  obtain ⟨J,⟨g,ok⟩,all⟩ := finish T ξ hT hx hx' u₁ v₁ u₂ v₂ sol init₁ h same
  obtain ⟨agree,last⟩ := all g ok
  have matched (v) := (tests v).matched (law v) (endpt v) (align v) (ok v)
  refine ⟨h,g,J,align,same,ok,?_,last (run.fromCorridor law edge pos align past read cover g ok) matched⟩
  intro v s hs'
  have hb := bounds (g v) (matched v).1 (matched v).2 s (by rwa [(ok v).stop])
  exact ⟨agree v s hs',hb.1,hb.2.1⟩

end
end Cusp.StripNorm
