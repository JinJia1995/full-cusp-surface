import ArcBudget
import ReferenceSlabs

/-!
# One threshold for the entrance and the two side bands

Transfer the initial mass to the restart slice before constructing any
of the comparison charts. On the second region both bands use the same
bound, uniformly in the time of comparison.
-/
namespace Cusp.Reg
open Set Filter Frame Chain FromGraph Normal SimpleWave StripNorm Strip
open scoped Topology ContDiff
noncomputable section

variable {ι κ E : Type} {D : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {l θ : D →L[ℝ] ℝ} {S : Q ι E → LocalEnergy.Form E} {A : E → E →L[ℝ] E}
  {K W : Set (Q ι E)} {M H L : ℝ} {U₀ : E} {n k N : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
open Entry

variable [DecidableEq ι] [FiniteDimensional ℝ E]
  {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
  {R : Region e t (Axes.origin e t) ax.L E k N L} {P : MovingRegion R ax.k}
  {s α β η : ℝ} {Z : Set (Icc lo up)} {U V : D → E}

variable [FiniteDimensional ℝ D] {τ : ℝ} {cut : D → ℝ}

set_option maxHeartbeats 8500000 in
theorem regular_strip (test : UniformTest b S K M H)
    (laws : SymbolLaws b S A K) (region : NormalRows.Region b K W)
    (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (ax : Axes e t a y θ l lo up ref.r)
    {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
    (first : MovingRegion pre ax.k) (second : MovingRegion aux ax.k)
    (join : Handoff pre aux first (Plane.T w x₀-τ) cut)
    (dom : JetDomain b A K) (he : 0 < η) (margin : JetMargin dom ref L η) (hL : 0 < L)
    (bound : ∀ s ∈ Icc (Plane.T w x₀-ref.r) (Plane.T w x₀+ref.r),
      ∀ u ∈ Icc (-(3*ref.r/2)) (3*ref.r/2), |ref.track s u| ≤ L)
    (hτ : 0 < τ) (hsmall : τ ≤ ref.r)
    (start : ∀ p ∈ Icc (-(3*ref.r/2)) (3*ref.r/2),
      0 < deriv (ref.track (Plane.T w x₀-τ)) p)
    (order : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
      ref.corridor.left s ≤ ref.corridor.right s ∧
      (∀ p ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)), 0 < deriv (ref.track s) p) ∧
      (∀ p ∈ Icc (ref.r/4) (3*ref.r/2), 0 < deriv (ref.track s) p)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u₁ v₁ u₂ v₂ : D → E,
      Prepared pre aux ax.k cut (f x₀) u₁ v₁ u₂ v₂ →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ δ^2 →
      ReferenceSlabs ref ax A first second v₁ v₂ τ →
      ∀ F : D → E, ∀ v ≤ Plane.T w x₀+τ, ArcAgreement ref ax u₁ u₂ F τ v →
      PlaneTests ref ax (dom.family test ax (f x₀) L pre.sys.order) first second u₁ v₁ u₂ v₂ F τ v := by
  obtain ⟨d₁,h₁,entry⟩ := first.arc_budget test laws region ref wave ax dom he margin hL
  obtain ⟨d₂,h₂,side⟩ := second.arc_budget test laws region ref wave ax dom he margin hL
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨δ,hd,pass⟩ := handoff_bounds join (lt_min h₁ h₂)
  refine ⟨δ,hd,?_⟩
  intro u₁ v₁ u₂ v₂ sol mass data F v hv agree
  obtain ⟨init,rest⟩ := pass 1 zero_le_one le_rfl (f x₀) u₁ v₁ u₂ v₂ sol (by simpa using mass)
  rw [one_mul] at init rest
  have hm := lt_min h₁ h₂
  have small₁ := init.trans (pow_le_pow_left₀ hm.le (min_le_left _ _) 2)
  have small₂ := rest.trans (pow_le_pow_left₀ hm.le (min_le_right _ _) 2)
  let T := Plane.T w x₀
  have hr := ref.width
  have time (s) (hs : s ∈ Icc (T-τ) (T+τ)) : |s-Plane.T w x₀| < 2*ref.r := by
    change |s-T| < 2*ref.r
    rw [abs_lt]
    constructor <;> linarith only [hs.1,hs.2,hsmall,hr]
  have size (s) (hs : s ∈ Icc (T-τ) (T+τ)) :=
    bound s ⟨(sub_le_sub_left hsmall T).trans hs.1,
      hs.2.trans (add_le_add le_rfl hsmall)⟩
  have sub (s) (hs : s ∈ Icc (T-τ) v) : s ∈ Icc (T-τ) (T+τ) := ⟨hs.1,hs.2.trans hv⟩
  have boxes (s) (hs : s ∈ Icc (T-τ) v) :=
    data.boxes wave s (sub s hs) (order s (sub s hs)).1 (order s (sub s hs)).2.1
      (order s (sub s hs)).2.2
  have label (s) (z : Icc lo up) : l (ax.point s z) ∈ Icc (-ref.r) ref.r := by
    rw [(ax.at_point s z).2]
    exact ax.label_mem z
  have cont : Continuous (fun z : Icc lo up => z.val ax.k) :=
    (continuous_apply ax.k).comp continuous_subtype_val
  refine ⟨fun z => data.initial.arcData data.entrance z (agree.initial z),
    fun s hs z => (data.left s (sub s hs)).arcData (boxes s hs).1 z (agree.left s hs z),
    fun s hs z => (data.right s (sub s hs)).arcData (boxes s hs).2 z (agree.right s hs z),?_,?_⟩
  · have hs : T-τ ∈ Icc (T-τ) (T+τ) := ⟨le_rfl,by linarith only [hτ]⟩
    have startTime : T-τ ∈ Icc pre.start pre.stop := join.stop ▸ right_mem_Icc.mpr pre.times
    refine entry _ _ sol.first small₁ data.preLaw _ startTime (time _ hs) _ _
      (by linarith only [hr]) ?_ start (size _ hs _ ?_) (size _ hs _ ?_)
      data.entrance data.initial _ isCompact_univ ?_
    · intro p hp
      rw [abs_lt]
      constructor <;> linarith only [hp.1,hp.2,hr]
    · constructor <;> linarith only [hr]
    · constructor <;> linarith only [hr]
    · intro z _
      have hz := label (T-τ) z
      constructor <;> linarith only [hz.1,hz.2,hr]
  · intro s hs
    have hh := sub s hs
    have active : s ∈ Icc aux.start aux.stop :=
      ⟨join.restart.le.trans hs.1,hh.2.trans data.stop⟩
    have ready := side _ _ sol.second small₂ data.auxLaw s active (time _ hh)
    have check := size _ hh
    constructor
    · refine ready _ _ (by linarith only [hr]) ?_ (order s hh).2.1
        (check _ ?_) (check _ ?_) (boxes s hs).1 (data.left s hh) _
        (isClosed_le cont continuous_const).isCompact ?_
      · intro p hp
        rw [abs_lt]
        constructor <;> linarith only [hp.1,hp.2,hr]
      · constructor <;> linarith only [hr]
      · constructor <;> linarith only [hr]
      · intro z hz
        rw [(ax.at_point s z).2]
        change z.val ax.k ≤ -(ref.r/2) at hz
        constructor <;> linarith only [hz,(ax.label_mem z).1,hr]
    · refine ready _ _ (by linarith only [hr]) ?_ (order s hh).2.2
        (check _ ?_) (check _ ?_) (boxes s hs).2 (data.right s hh) _
        (isClosed_le continuous_const cont).isCompact ?_
      · intro p hp
        rw [abs_lt]
        constructor <;> linarith only [hp.1,hp.2,hr]
      · constructor <;> linarith only [hr]
      · constructor <;> linarith only [hr]
      · intro z hz
        rw [(ax.at_point s z).2]
        change ref.r/2 ≤ z.val ax.k at hz
        constructor <;> linarith only [hz,(ax.label_mem z).2,hr]

end
end Cusp.Reg
