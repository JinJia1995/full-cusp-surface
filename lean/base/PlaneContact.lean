import PlaneReduce
import LevelFamily
import LevelBlowup

/-!
# From a plane datum and a physical family to first contact

The plane wave determines the label radius and the comparison rate.
Each regular physical prefix specifies a strictly bracketed branch.
The resulting spacings agree on overlaps. Under the physical restart
and comparison hypotheses the common limiting spacing has a zero and
the physical derivative diverges along that label.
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

set_option maxHeartbeats 9500000 in
theorem UniformTest.datum_contact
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
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ ax.period t₀ v,
    SameFibers h →
    ∃ J : ℝ → Icc lo up → ℝ,
    (∃ g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax,
      ∀ v, Realizes (h v) (g v)) ∧
    ∀ g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax,
    (∀ v, Realizes (h v) (g v)) →
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s) ∧
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}, PhysicalRun g (n+1) K μ n u₁ u₂ →
    (∀ v, Reg.Matched w first u₁ v₁ X t₀ univ (g v).q r (g v).φ ψ (g v).U ∧
      ∀ s ∈ Icc t₀ (g v).stop,
        Reg.Matched w second u₂ v₂ X s (leftBand ax.k ref.r) (g v).q r (g v).φ ψ (g v).U ∧
        Reg.Matched w second u₂ v₂ X s (rightBand ax.k ref.r) (g v).q r (g v).φ ψ (g v).U) →
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ Breakdown h g z c ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨ref⟩ := wave.window room
  refine ⟨ref,?_⟩
  intro lo up ax τ hτ hsmall tstar t₀ Tmax r ψ X c U₀
  have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ
    (wave.smooth.comp ref.smooth) ref.smooth (wave.speed.comp ref.smooth)
  obtain ⟨N₀,est⟩ := u.reference_contact (I := I) wave hs hnorm hd p hv hadj ref ax τ hτ hsmall
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w' pre aux first second cut join
  obtain ⟨ρ,δ,hρ,hρc,hδ,bound⟩ := est N hN w' pre aux first second cut join
  refine ⟨ρ,δ,hρ,hρc,hδ,?_⟩
  intro T ξ hT hx hx' u₁ v₁ u₂ v₂ sol initial h same
  obtain ⟨g₀,J,ok₀,agree₀⟩ := realize_family ax.continuous hr h same
  refine ⟨J,⟨g₀,ok₀⟩,?_⟩
  intro g ok
  have agree (v : Ico t₀ (min T Tmax)) (s : ℝ) (hs' : s ∈ Icc t₀ (v : ℝ)) :
      graphJ (g v).q X s = J s := by
    rw [← agree₀ v s hs']
    funext z
    obtain ⟨p,j⟩ := (ok v).inverse s hs' z
    obtain ⟨p₀,j₀⟩ := (ok₀ v).inverse s hs' z
    have eq := p₀.2.2 _ (Ioo_subset_Icc_self p.1) p.2.1
    rw [j,j₀,eq]
  refine ⟨agree,?_⟩
  intro Z inst μ run cover
  obtain ⟨late,time,G,cont,lim,nonneg,z,zero,rate⟩ :=
    bound T J ξ hT hx hx' u₁ v₁ u₂ v₂ sol initial g run (fun v => (ok v).stop) agree cover
  refine ⟨late,time,G,cont,lim,nonneg,z,zero,?_,rate⟩
  exact Realizes.blowup ok agree hT late ref.positive z
    (fun s hs' => ⟨(rate s hs').1.trans (rate s hs').2.1,(rate s hs').2.2⟩)

end
end Cusp.StripNorm
