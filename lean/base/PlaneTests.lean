import PlaneWalls
import BandClearance
import PatchCover
import PlaneReduce

/-!
# Comparison on the trajectories of a plane reference

The entrance uses the full interval between the two outer trajectories.
Each later comparison uses an interval on one side of the central label.
We first bound the displacement of both comparison charts by a common
margin. This places the actual positions in the regions where the
physical solutions agree. The same intervals give the endpoint tests.
-/
namespace Cusp.StripNorm
open Set Frame FromGraph Normal SimpleWave Strip
open scoped ContDiff
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {K : Set (Q ι E)}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {n k N : ℕ} {lo up : Point n} {x : I → D}
  {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}

structure PlaneTests (ref : Reference b f w x₀ K) (ax : Axes e t a y θ l lo up ref.r)
    (pair : Entry.RegularPair e t a y b l A (f x₀) x k N U V Φ Ψ P Q₀)
    {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N pair.L}
    (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
    (u₁ v₁ u₂ v₂ W : D → E) (τ v : ℝ) : Prop where
  initial : ∀ z, Reg.ArcData ref first u₁ v₁ W (Plane.T w x₀-τ) a l
    (ax.point (Plane.T w x₀-τ) z) (-(3*ref.r/2)) (3*ref.r/2)
  left : ∀ s ∈ Icc (Plane.T w x₀-τ) v, ∀ z, Reg.ArcData ref second u₂ v₂ W s a l
    (ax.point s z) (-(3*ref.r/2)) (-(ref.r/4))
  right : ∀ s ∈ Icc (Plane.T w x₀-τ) v, ∀ z, Reg.ArcData ref second u₂ v₂ W s a l
    (ax.point s z) (ref.r/4) (3*ref.r/2)
  entry : Reg.PatchCover pair first u₁ v₁ ax.point (Plane.T w x₀-τ) univ
    (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) (planePosition l θ ref.ξ (w ∘ ref.ξ))
  sides : ∀ s ∈ Icc (Plane.T w x₀-τ) v,
    Reg.PatchCover pair second u₂ v₂ ax.point s (leftBand ax.k ref.r)
      (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) (planePosition l θ ref.ξ (w ∘ ref.ξ)) ∧
    Reg.PatchCover pair second u₂ v₂ ax.point s (rightBand ax.k ref.r)
      (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) (planePosition l θ ref.ξ (w ∘ ref.ξ))

variable [FiniteDimensional ℝ E] {cut : D → ℝ} {τ : ℝ}

set_option maxHeartbeats 7000000 in
theorem PlaneTests.budget (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (ax : Axes e t a y θ l lo up ref.r)
    (pair : Entry.RegularPair e t a y b l A (f x₀) x k N U V Φ Ψ P Q₀)
    {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N pair.L}
    (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
    (join : Reg.Handoff pre aux first (Plane.T w x₀-τ) cut)
    (hτ : 0 < τ) (hsmall : τ ≤ ref.r)
    (start : ∀ p ∈ Icc (-(3*ref.r/2)) (3*ref.r/2),
      0 < deriv (ref.track (Plane.T w x₀-τ)) p)
    (order : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
      ref.corridor.left s ≤ ref.corridor.right s ∧
      (∀ p ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)), 0 < deriv (ref.track s) p) ∧
      (∀ p ∈ Icc (ref.r/4) (3*ref.r/2), 0 < deriv (ref.track s) p)) :
    ∃ d : ℝ, 0 < d ∧ ∀ u₁ v₁ u₂ v₂ : D → E,
      Reg.Prepared pre aux ax.k cut (f x₀) u₁ v₁ u₂ v₂ →
      Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ d^2 →
      ∀ (W : D → E) (v : ℝ), v ≤ Plane.T w x₀+τ → ContDiff ℝ ∞ W →
      PlaneTests ref ax pair first second u₁ v₁ u₂ v₂ W τ v →
      PhysicalTests ax pair first second u₁ v₁ u₂ v₂
        (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) (planePosition l θ ref.ξ (w ∘ ref.ξ))
        ref.corridor W (Plane.T w x₀-τ) v 1 (ref.r/2) := by
  letI := FiniteDimensional.complete ℝ E
  let T := Plane.T w x₀
  let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  have hψ : ContDiff ℝ ∞ ψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  have time (s) (hs : s ∈ Icc (T-τ) (T+τ)) : |s-T| < 2*ref.r := by
    rw [abs_lt]
    constructor <;> linarith only [hs.1,hs.2,hsmall,ref.width]
  have inside (p : ℝ) (hp : p ∈ Icc (-(3*ref.r/2)) (3*ref.r/2)) : |p| < 2*ref.r :=
    (abs_le.mpr hp).trans_lt (by linarith only [ref.width])
  have coord (s) (z : Icc lo up) : ψ (ax.point s z) = ref.track s (z.val ax.k) := by
    simp only [ψ,planePosition,(ax.at_point s z).1,(ax.at_point s z).2,Reference.track]
  have label (z : Icc lo up) : z.val ax.k ∈ Icc (-ref.r) ref.r :=
    ⟨ax.left.ge.trans (z.property.1 ax.k),(z.property.2 ax.k).trans ax.right.le⟩
  have chart (s : ℝ) (z : Icc lo up) :
      ax.point s z = Axes.origin e t s + ax.L z.val := rfl
  obtain ⟨η,hη,entrance,bands⟩ := ref.clearance wave hτ start order
  obtain ⟨d₁,h₁,one⟩ := Reg.PatchCover.budget pair first ax.normal chart hη
  obtain ⟨d₂,h₂,two⟩ := Reg.PatchCover.budget pair second ax.normal chart hη
  obtain ⟨d,hd,transfer⟩ := Reg.handoff_bounds join (lt_min h₁ h₂)
  refine ⟨d,hd,?_⟩
  intro u₁ v₁ u₂ v₂ sol init W v endpt smooth p
  have mass := transfer 1 zero_le_one le_rfl (f x₀) u₁ v₁ u₂ v₂ sol (by rwa [one_mul])
  rw [one_mul] at mass
  have firstTest := one u₁ v₁ sol.first
    (mass.1.trans (pow_le_pow_left₀ (lt_min h₁ h₂).le (min_le_left _ _) 2))
  have otherTest := two u₂ v₂ sol.second
    (mass.2.trans (pow_le_pow_left₀ (lt_min h₁ h₂).le (min_le_right _ _) 2))
  have sub (s) (hs : s ∈ Icc (T-τ) v) : s ∈ Icc (T-τ) (T+τ) := ⟨hs.1,hs.2.trans endpt⟩
  have initial (z : Icc lo up) :=
    (p.initial z).wall wave (by linarith only [ref.width]) inside
      (time (T-τ) ⟨le_rfl,by linarith only [hτ]⟩) start sol.first.regular.hv smooth
      (α := -ref.r) (β := ref.r) (by linarith) (by linarith)
  have left (s) (hs : s ∈ Icc (T-τ) v) (z : Icc lo up) :=
    (p.left s hs z).wall wave (by linarith only [ref.width])
      (fun u hu => inside u ⟨hu.1,by linarith only [hu.2,ref.width]⟩)
      (time s (sub s hs)) (order s (sub s hs)).2.1 sol.second.regular.hv smooth
      (α := -ref.r) (β := -ref.r) (by linarith) (by linarith only [ref.width])
  have right (s) (hs : s ∈ Icc (T-τ) v) (z : Icc lo up) :=
    (p.right s hs z).wall wave (by linarith only [ref.width])
      (fun u hu => inside u ⟨by linarith only [hu.1,ref.width],hu.2⟩)
      (time s (sub s hs)) (order s (sub s hs)).2.2 sol.second.regular.hv smooth
      (α := ref.r) (β := ref.r) (by linarith only [ref.width]) (by linarith)
  refine ⟨fun s hs => (order s (sub s hs)).1,initial,left,right,?_,?_⟩
  · refine firstTest (T-τ) univ _ ψ W _ _ p.entry hψ ?_
    intro z _ q hq
    rw [coord] at hq
    have loc := entrance _ (label z) q hq
    exact ⟨loc,(initial z).related q loc⟩
  intro s hs
  obtain ⟨before,after⟩ := bands s (sub s hs)
  have mid := (order s (sub s hs)).1
  obtain ⟨pl,pr⟩ := p.sides s hs
  constructor
  · refine otherTest s _ _ ψ W _ _ pl hψ ?_
    intro z hz q hq
    rw [coord] at hq
    have loc := before (z.val ax.k) ⟨(label z).1,hz⟩ q hq
    exact ⟨⟨loc.1,loc.2.trans (mid.trans (right s hs z).order)⟩,
      (left s hs z).related q loc⟩
  · refine otherTest s _ _ ψ W _ _ pr hψ ?_
    intro z hz q hq
    rw [coord] at hq
    have loc := after (z.val ax.k) ⟨hz,(label z).2⟩ q hq
    exact ⟨⟨(left s hs z).order.trans (mid.trans loc.1),loc.2⟩,
      (right s hs z).related q loc⟩

end
end Cusp.StripNorm
