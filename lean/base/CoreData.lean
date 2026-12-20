import Relabel
import LevelInterval

/-!
# Inversion on an interval of positive slope

The four positions in a corridor depend only on time. The two outer
intervals are covered by regular comparison solutions. At an interior
root we test the physical equation and the symbol at a single point.
The positivity used here is temporary. It will be proved by continuation.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ v s T Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {U : D → E}

structure Corridor where
  m : ℝ → ℝ
  M : ℝ → ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  cm : Continuous m
  cM : Continuous M
  cl : Continuous left
  cr : Continuous right

variable {C : Corridor}

def Increasing (ax : Axes e t a y θ l lo up R) (b : Symbols ι E) (C : Corridor)
    (U : D → E) (t₀ v : ℝ) : Prop :=
  ∀ s ∈ Icc t₀ v, ∀ z p, p ∈ Icc (C.m s) (C.M s) → 0 < branchSlope e a l b U (ax.point s z) p

structure BoundaryControl (ax : Axes e t a y θ l lo up R) (b : Symbols ι E) (U₀ : E)
    (C : Corridor) (U : D → E) (t₀ v : ℝ) : Prop where
  order : ∀ s ∈ Icc t₀ v, C.m s ≤ C.left s ∧ C.left s ≤ C.right s ∧ C.right s ≤ C.M s
  initial : ∀ z p, p ∈ Icc (C.m t₀) (C.M t₀) → 0 < branchSlope e a l b U (ax.point t₀ z) p
  ends : ∀ s ∈ Icc t₀ v, ∀ z p, p ∈ Icc (C.m s) (C.left s) ∪ Icc (C.right s) (C.M s) →
    0 < branchSlope e a l b U (ax.point s z) p
  labels : ∀ s ∈ Icc t₀ v, ∀ z, let P := branchLabel e a l b U₀ U (ax.point s z)
    P (C.m s) < -R ∧ -R < P (C.left s) ∧ P (C.right s) < R ∧ R < P (C.M s)

structure CoreLaw (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (r : D → Q ι E) (A : E → E →L[ℝ] E) (U₀ : E)
    (C : Corridor) (U : D → E) (t₀ v : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  periodic : ∀ i, Function.Periodic U (ax.period i)
  test : ∀ s ∈ Icc t₀ v, ∀ z p, let x := ax.point s z
    InnerRoot (branchLabel e a l b U₀ U x) (C.m s) (C.M s) (l x) p →
    0 < branchSlope e a l b U x p →
    LevelLaw e t a y b r (fun _ => p) l U A U₀ x ∧ Medium b S (levelGraph e a y l b U (fun _ => p) x)

def OnCorridor (C : Corridor) (U : D → E)
    (h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s) : Prop :=
  h.u = U ∧ h.lo = C.m ∘ θ ∧ h.hi = C.M ∘ θ

set_option maxHeartbeats 3600000 in
omit [Fintype ι] [DecidableEq ι] in
/-- This part uses only the scalar label. It precedes any evaluation
of the eigenvector at the recovered state and transverse slopes. -/
theorem BoundaryControl.bracket (edge : BoundaryControl ax b U₀ C U t₀ v)
    (smooth : ContDiff ℝ ∞ U) (periodic : ∀ i, Function.Periodic U (ax.period i))
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) (hs : s ∈ Icc t₀ v)
    (pos : Increasing ax b C U t₀ s) :
    ∃ B, Bracket e a θ l b U₀ U ax.period (C.m ∘ θ) (C.M ∘ θ) B ∧
      ∀ τ ∈ Icc t₀ s, ∀ z, (θ (ax.point τ z),l (ax.point τ z)) ∈ B := by
  let m := C.m ∘ θ
  let M := C.M ∘ θ
  let K := Icc t₀ s ×ˢ Icc (-R) R
  have time (p : ℝ × ℝ) (hp : p ∈ K) : p.1 ∈ Icc t₀ v := ⟨hp.1.1,hp.1.2.trans hs.2⟩
  have read (p : ℝ × ℝ) (z : Icc lo up) :
      θ (ax.representative p z) = p.1 ∧ l (ax.representative p z) = p.2 :=
    ⟨congrArg Prod.fst (ax.representative_coord p z),congrArg Prod.snd (ax.representative_coord p z)⟩
  have bounds (p : ℝ × ℝ) (hp : p ∈ K) (z : Icc lo up) :
      let x := ax.representative p z
      m x ≤ M x ∧ branchLabel e a l b U₀ U x (m x) < l x ∧ l x < branchLabel e a l b U₀ U x (M x) := by
    obtain ⟨h₁,h₂,h₃⟩ := edge.order _ (time p hp)
    obtain ⟨hl,_,_,hr⟩ := edge.labels _ (time p hp) z
    dsimp only [m,M,Function.comp_apply]
    rw [(read p z).1,(read p z).2]
    simp only [Axes.representative,branchLabel_shift ax.frame.2.1]
    exact ⟨h₁.trans (h₂.trans h₃),hl.trans_le hp.2.1,hp.2.2.trans_lt hr⟩
  have slope (p : ℝ × ℝ) (hp : p ∈ K) (z : Icc lo up) :
      let x := ax.representative p z
      ∀ q ∈ Icc (m x) (M x), 0 < branchSlope e a l b U x q := by
    dsimp only [m,M,Function.comp_apply]
    rw [(read p z).1]
    intro q hq
    rw [Axes.representative,branchSlope_shift ax.frame.2.1]
    exact pos _ hp.1 z q hq
  have per (f : ℝ → ℝ) (i) : Function.Periodic (f ∘ θ) (ax.period i) := by
    intro x
    simp [Function.comp_apply,(ax.common_period i).1]
  obtain ⟨B,sub,hB⟩ := bracket_open ax.representative ax.representative_continuous
    (fun i => (ax.common_period i).1) (fun i => (ax.common_period i).2)
    (C.cm.comp θ.continuous) (C.cM.comp θ.continuous) (per C.m) (per C.M)
    smooth periodic
    (ax.representative_cover U (fun p => C.m p.1) (fun p => C.M p.1)
      (ax.representative_exists U span periodic)) bounds slope
  refine ⟨B,hB,?_⟩
  intro τ hτ z
  apply sub
  rw [(ax.at_point τ z).1,(ax.at_point τ z).2]
  exact ⟨hτ,ax.left.ge.trans (z.property.1 ax.k),(z.property.2 ax.k).trans ax.right.le⟩

set_option maxHeartbeats 3600000 in
theorem CoreLaw.invert (law : CoreLaw ax b S r A U₀ C U t₀ v)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (edge : BoundaryControl ax b U₀ C U t₀ v) (hs : s ∈ Icc t₀ v)
    (pos : Increasing ax b C U t₀ s) :
    ∃ h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s, OnCorridor C U h := by
  let m := C.m ∘ θ
  let M := C.M ∘ θ
  obtain ⟨B,hB,contained⟩ := edge.bracket law.smooth law.periodic span hs pos
  have htest : ∀ τ ∈ Icc t₀ s, ∀ z p, let x := ax.point τ z
      InnerRoot (branchLabel e a l b U₀ U x) (m x) (M x) (l x) p →
      LevelLaw e t a y b r (fun _ => p) l U A U₀ x ∧
      Medium b S (levelGraph e a y l b U (fun _ => p) x) := by
    intro τ hτ z p
    dsimp only [m,M,Function.comp_apply]
    rw [(ax.at_point τ z).1]
    intro root
    exact law.test τ ⟨hτ.1,hτ.2.trans hs.2⟩ z p root
      (pos τ hτ z p (Ioo_subset_Icc_self root.1))
  let h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s :=
    ⟨U,m,M,B,hB,contained,htest⟩
  exact ⟨h,rfl,rfl,rfl⟩

end
end Cusp.StripNorm
