import PlaneTests
import JetCloseness
import FiberJet

/-!
# An interval of physical positions in a moving cell

Only the distinguished coordinate changes along a label line. The
other coordinates stay within the fixed transverse faces. We also
record the coefficient identity that expresses the comparison system
in the physical directions of the wave.
-/
namespace Cusp.Reg
open Set Filter Chain Entry Normal SimpleWave Strip
open scoped Topology

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {y : ι → κ} {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R₀ : ℝ}

def Region.Compatible [Fintype ι] (R : Region e t o L E k N B) (a : κ) (y : ι → κ)
    (b : Symbols ι E) (A : E → E →L[ℝ] E) : Prop :=
  ∀ v : E, ∀ d : κ → E, (∑ j, R.C j v (d (R.dir j))) =
    A v (d a) + ∑ i, b.D i v (d (y i))

def BoxContains (ax : Axes e t a y θ l lo up R₀)
    {R : Region e t (Axes.origin e t) ax.L E k N B} (P : MovingRegion R ax.k)
    (s m M : ℝ) : Prop :=
  P.d.left s ax.k ≤ m ∧ M ≤ P.d.right s ax.k ∧
    ∀ i, i ≠ ax.k → R.lo i ≤ lo i ∧ up i ≤ R.up i

variable {ax : Axes e t a y θ l lo up R₀}
  {R : Region e t (Axes.origin e t) ax.L E k N B} {P : MovingRegion R ax.k}
  {s m M : ℝ}

theorem BoxContains.coordinate (h : BoxContains ax P s m M) (z : Icc lo up)
    (p : ℝ) (hp : p ∈ Icc m M) :
    z.val + (p-l (ax.point s z)) • (Pi.single ax.k 1 : Point n) ∈
      Icc (P.d.left s) (P.d.right s) := by
  rw [(ax.at_point s z).2]
  let u := z.val + (p-z.val ax.k) • (Pi.single ax.k 1 : Point n)
  have bounds (i : Fin (n+1)) : P.d.left s i ≤ u i ∧ u i ≤ P.d.right s i := by
    by_cases hi : i = ax.k
    · subst i
      rw [show u ax.k = p by simp [u]]
      exact ⟨h.1.trans hp.1,hp.2.trans h.2.1⟩
    · obtain ⟨left,right⟩ := h.2.2 i hi
      have coord : u i = z.val i := by simp [u,Pi.single_eq_of_ne hi]
      rw [coord,Cone.left,Cone.right,if_neg hi,if_neg hi]
      exact ⟨left.trans (z.property.1 i),(z.property.2 i).trans right⟩
  exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩

theorem BoxContains.cover (h : BoxContains ax P s m M) (z : Icc lo up)
    (p : ℝ) (hp : p ∈ Icc m M) :
    ∃ u ∈ Icc (P.d.left s) (P.d.right s), Axes.origin e t s + ax.L u = ax.labelLine s z p := by
  refine ⟨_,h.coordinate z p hp,?_⟩
  rw [map_add,map_smul,ax.normal,← add_assoc]
  rfl

theorem BoxContains.slice (h : BoxContains ax P s m M) (Φ : D → ℝ) {Z : Set (Icc lo up)}
    (sub : ∀ z ∈ Z, Φ (ax.point s z) ∈ Icc m M) :
    sliceMap ax.k (Axes.origin e t s) ax.L l Φ '' (Subtype.val '' Z) ⊆
      Icc (P.d.left s) (P.d.right s) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact h.coordinate z _ (sub z hz)

variable [Fintype ι] {b : Symbols ι E} {A : E → E →L[ℝ] E} {U V : D → E}

theorem Region.Compatible.equation {S : Region e t o L E k N B}
    (law : S.Compatible a y b A) {x : D} (sol : Solves e t S.dir S.C U x) :
    ∀ᶠ u in 𝓝 x, mixed e [t] U u + A (U u) (mixed e [a] U u) +
      (∑ i, b.D i (U u) (mixed e [y i] U u)) = 0 := by
  filter_upwards [sol] with u hu
  have sum := law (U u) (fun i => directional e i U u)
  rw [sum,← add_assoc] at hu
  exact hu

theorem BoxContains.equations (h : BoxContains ax P s m M)
    (law : R.Compatible a y b A) (sol : Live R ax.k U V) (hs : s ∈ Icc R.start R.stop)
    (z : Icc lo up) (p : ℝ) (hp : p ∈ Icc m M) :
    (∀ᶠ u in 𝓝 (ax.labelLine s z p), mixed e [t] U u + A (U u) (mixed e [a] U u) +
      (∑ i, b.D i (U u) (mixed e [y i] U u)) = 0) ∧
    (∀ᶠ u in 𝓝 (ax.labelLine s z p), mixed e [t] V u + A (V u) (mixed e [a] V u) +
      (∑ i, b.D i (V u) (mixed e [y i] V u)) = 0) := by
  obtain ⟨u,hu,loc⟩ := h.cover z p hp
  have wide : u ∈ Icc R.lo R.up :=
    ⟨(P.d.outer hs.1).1.trans hu.1,hu.2.trans (P.d.outer hs.1).2⟩
  rw [← loc]
  exact ⟨law.equation (sol.regular.left s hs ⟨u,wide⟩),
    law.equation (sol.regular.right s hs ⟨u,wide⟩)⟩

end Cusp.Reg
