import PlaneReduce
import SpectralSlope
import SpectralEntry

/-!
# A single smallness threshold for the two continuation arguments

We choose the size of the perturbation after fixing the reference wave
and the regular comparison regions. The entry comparison places the first
jet in the interior of the coefficient set. For every later prefix on
which the graph equations are valid, the low order estimate keeps the jet
within the same fixed distance of the reference.
-/
namespace Cusp.StripNorm
open Set Frame Chain FromGraph Normal SimpleWave Strip
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {n k N : ℕ} {lo up : Point n} {R : ℝ} {x : I → D}
  {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}


variable {ax : Axes e t a y θ l lo up R}
  {w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀}
  {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L}
  {first : Reg.MovingRegion pre ax.k} {second : Reg.MovingRegion aux ax.k}
  {u₁ v₁ u₂ v₂ W : D → E} {r : D → Q ι E} {ψ : D → ℝ}
  {C : Corridor} {t₀ v γ ε : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem PhysicalTests.cut
    (p : PhysicalTests ax w first second u₁ v₁ u₂ v₂ r ψ C W t₀ v γ ε) {s} (hs : s ≤ v) :
    PhysicalTests ax w first second u₁ v₁ u₂ v₂ r ψ C W t₀ s γ ε :=
  ⟨fun τ ht => p.order τ ⟨ht.1,ht.2.trans hs⟩,p.initial,
   fun τ ht => p.left τ ⟨ht.1,ht.2.trans hs⟩,
   fun τ ht => p.right τ ⟨ht.1,ht.2.trans hs⟩,p.entry,
   fun τ ht => p.sides τ ⟨ht.1,ht.2.trans hs⟩⟩

end
end Cusp.StripNorm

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

set_option maxHeartbeats 8000000 in
theorem UniformTest.physical_bounds
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (laws : SymbolLaws b S A K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (ref : Reference b f w x₀ K) (ax : Axes e t a y θ l lo up ref.r)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ ref.r) :
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let U₀ := f x₀
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∀ γ ε : ℝ, 0 < γ → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ δ^2 →
    ∀ (C : Corridor) (F : D → E) (v : ℝ),
    (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    ContDiff ℝ ∞ F → (∀ i, Function.Periodic F (ax.period i)) →
    t₀ ≤ v → v ≤ Tmax →
    PhysicalTests ax w first second u₁ v₁ u₂ v₂ r ψ C F t₀ v γ ε →
    BoundaryControl ax b U₀ C F t₀ v ∧
      (RootEquation ax b A U₀ C F t₀ v →
       Increasing ax b C F t₀ v ∧ RootRange ax b U₀ C F t₀ v K ∧
         CoreLaw ax b S r A U₀ C F t₀ v) := by
  intro tstar t₀ Tmax r ψ U₀
  let X := ax.point
  let c := ref.c
  letI := ax.nonempty
  have hΓ := wave.smooth.comp ref.smooth
  have hw := wave.speed.comp ref.smooth
  have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ hΓ ref.smooth hw
  have htime (s) (hs' : s ∈ Icc t₀ Tmax) : |s - tstar| < 2*ref.r := by
    change tstar - τ ≤ s ∧ s ≤ tstar + τ at hs'
    rw [abs_lt]
    constructor <;> linarith only [hs'.1,hs'.2,hsmall,hτ]
  have coords (s : ℝ) (z : Icc lo up) :
      r (X s z) = profileAt ι f w ref.ξ s (z.val ax.k) := by
    simp only [r,X,planeState,(ax.at_point s z).1,(ax.at_point s z).2,profileAt,Function.comp_apply]
  have fit (s) (hs' : s ∈ Icc t₀ Tmax) (z) :
      r (X s z) ∈ interior K ∧ (r (X s z)).2.1.1 < 1 := by
    rw [coords]
    exact ref.fits _ _ (htime s hs') (ax.reach z)
  obtain ⟨ε₀,he,margin⟩ := reference_margin (r := fun s z => r (ax.point s z))
    (hr.continuous.comp ax.continuous) (fun s ht z => (fit s ht z).1)
  have hc : 0 < c/100 := div_pos ref.positive (by norm_num)
  let α := min 1 (ε₀/(c/100))
  have ha : 0 < α := lt_min one_pos (div_pos he hc)
  have close : α*(c/100) ≤ ε₀ := (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨N₀,estimate⟩ :=
    (UniformTest.reference_estimates.{_,_,0} (I := I) u wave hs hnorm hd p hv hadj ref ax τ hτ hsmall).1
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w' pre aux first second cut join γ ε hγ hε
  obtain ⟨d₁,h₁,prefixes⟩ := estimate N hN w' pre aux first second cut join
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨d₂,h₂,entry⟩ :=
    Reg.PhysicalMatch.spectral_entry (X := ax.point) w' first ax.normal (fun _ _ => rfl) he
  obtain ⟨d₃,h₃,wall⟩ := Reg.wall_budget second join b hγ hε
  let δ := min (α*d₁) (min d₂ d₃)
  have hd' : 0 < δ := lt_min (mul_pos ha h₁) (lt_min h₂ h₃)
  refine ⟨δ,hd',?_⟩
  intro u₁ v₁ u₂ v₂ sol mass C F v span smooth per start stop tests
  have small (d : ℝ) (le : δ ≤ d) := mass.trans (pow_le_pow_left₀ hd'.le le 2)
  have init₁ := small (α*d₁) (min_le_left _ _)
  have init₂ : Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ pre.start ≤ d₂^2 := by
    rw [join.start]
    exact small d₂ ((min_le_right _ _).trans (min_le_left _ _))
  have init₃ := small d₃ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨one,two⟩ := wall U₀ u₁ v₁ u₂ v₂ sol init₃
  have edge := tests.boundary one two
  refine ⟨edge,?_⟩
  intro eqn
  have initial : EntryRange ax b U₀ C F t₀ K := by
    intro z q point root
    exact margin t₀ ⟨le_rfl,start.trans stop⟩ z _
      (entry u₁ v₁ sol.first init₂ t₀ univ r ψ F (C.m t₀) (C.M t₀)
        tests.entry smooth z (mem_univ _) q root)
  have localLaw (s) (ht : s ∈ Icc t₀ v) (inside : RootRange ax b U₀ C F t₀ s K) :
      CoreLaw ax b S r A U₀ C F t₀ s :=
    laws.core p u hs hadj hΓ ref.smooth hw smooth per (eqn.cut ht.2) inside
  have bounds := prefixes α ha.le (min_le_left _ _) u₁ v₁ u₂ v₂ sol init₁
  have est : IntervalControl ax b S r A U₀ C F t₀ v Tmax ε₀ c := by
    intro s ht law h align g ok z
    obtain ⟨init,side⟩ := (tests.cut ht.2).matched law ⟨ht.1,le_rfl⟩ align ok
    have hb := bounds g init side s ⟨ht.1,ok.stop.ge⟩
    exact ⟨(g.close_value (planePosition_smooth l θ ref.smooth hw) ax.continuous
      hb.2.1 z).trans close,hb.2.2 z⟩
  exact u.spectral_closure p.compact hr smooth per span edge stop margin initial localLaw est
    ref.positive start

end
end Cusp.StripNorm
