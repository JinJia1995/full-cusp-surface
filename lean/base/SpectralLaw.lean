import CoreData
import PlaneCell
import UniformTest

/-!
# From pointwise symbol identities to equations at a physical root

The eigenpair depends on the state and the transverse slopes. To vary
these arguments near an interior point of the coefficient region, keep
the spacing and the remaining columns fixed. The same variation gives
smoothness of the polarization on a neighborhood of the arguments.
The physical equation is tested at the position of the root, before
any inverse function is chosen.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {A : E → E →L[ℝ] E} {K : Set (Q ι E)} {M H : ℝ} {q : Q ι E}

/-- The two identities are checked independently of the physical solution. -/
structure SymbolLaws (b : Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (A : E → E →L[ℝ] E) (K : Set (Q ι E)) : Prop where
  matrix : ∀ q ∈ interior K, let p := Symbols.uk q
    A p.1 = b.M p + b.Λ p • ContinuousLinearMap.id ℝ E + ∑ i, p.2 i • b.D i p.1
  transverse : ∀ q ∈ interior K, ∀ i v w,
    S q v (b.D i q.1 w) = S q w (b.D i q.1 v)

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] in
theorem vary_arguments (hq : q ∈ interior K) :
    ∀ᶠ p in 𝓝 (Symbols.uk q), (p.1,(q.2.1.1,p.2),q.2.2) ∈ interior K := by
  let insert : E × (ι → ℝ) → Q ι E := fun p => (p.1,(q.2.1.1,p.2),q.2.2)
  have cont : Continuous insert :=
    continuous_fst.prodMk ((continuous_const.prodMk continuous_snd).prodMk continuous_const)
  exact (cont.tendsto (Symbols.uk q)).eventually (isOpen_interior.mem_nhds
    (show insert (Symbols.uk q) ∈ interior K from hq))

omit [DecidableEq ι] in
theorem SymbolLaws.near (laws : SymbolLaws b S A K) {W : Set (Q ι E)}
    (region : NormalRows.Region b K W) (hq : q ∈ interior K) :
    (∀ᶠ p in 𝓝 (Symbols.uk q), A p.1 =
      b.M p + b.Λ p • ContinuousLinearMap.id ℝ E + ∑ i, p.2 i • b.D i p.1) ∧
    (∀ᶠ p in 𝓝 (Symbols.uk q), b.ℓ (b.R p) = 1) ∧
    (∀ᶠ p in 𝓝 (Symbols.uk q), b.M p (b.R p) = 0) := by
  have h := vary_arguments hq
  exact ⟨h.mono fun _ hp => laws.matrix _ hp,
    h.mono fun _ hp => (region.simple _ (interior_subset hp)).choose_spec.normalized,
    h.mono fun _ hp => (region.simple _ (interior_subset hp)).choose_spec.annihilates⟩

theorem SymbolLaws.medium (laws : SymbolLaws b S A K) (u : UniformTest b S K M H)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hadj : ∀ z ∈ K, ∀ v w, S z ((b.coeff z).M v) w = S z v ((b.coeff z).M w))
    (hq : q ∈ interior K) : Medium b S q := by
  have hk : q ∈ K := interior_subset hq
  refine ⟨u.regular q hk,?_,(hs q hk).differentiableAt le_rfl,?_,u.symm q hk,
    fun v w => (hadj q hk v w).symm.trans (u.symm q hk _ _),laws.transverse q hq⟩
  · exact (vary_arguments hq).mono fun _ hp => (u.regular _ (interior_subset hp)).R
  · intro v
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le u.metric)
    rw [mul_zero]
    exact (sq_nonneg _).trans (u.form q hk v).reverse

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R t₀ v : ℝ} {ax : Axes e t a y θ l lo up R}
  {U₀ : E} {U : D → E} {C : Corridor} {Γ : ℝ → E} {ξ speed : ℝ → ℝ}

/-- The physical equation near a point with the prescribed label. -/
def RootEquation (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (A : E → E →L[ℝ] E) (U₀ : E) (C : Corridor) (U : D → E) (t₀ v : ℝ) : Prop :=
  ∀ s ∈ Icc t₀ v, ∀ z p, let x := ax.point s z
    p ∈ Ioo (C.m s) (C.M s) → branchLabel e a l b U₀ U x p = l x →
    ∀ᶠ u in 𝓝 (x + (p-l x) • e a), mixed e [t] U u +
      A (U u) (mixed e [a] U u) + (∑ i, b.D i (U u) (mixed e [y i] U u)) = 0

/-- Only the first physical jet at a unique root with positive slope
is used to test membership in the coefficient region. -/
def RootRange (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (U₀ : E) (C : Corridor) (U : D → E) (t₀ v : ℝ) (K : Set (Q ι E)) : Prop :=
  ∀ s ∈ Icc t₀ v, ∀ z p, let x := ax.point s z
    InnerRoot (branchLabel e a l b U₀ U x) (C.m s) (C.M s) (l x) p →
    0 < branchSlope e a l b U x p → levelGraph e a y l b U (fun _ => p) x ∈ interior K

theorem SymbolLaws.core (laws : SymbolLaws b S A K) {W : Set (Q ι E)}
    (region : NormalRows.Region b K W) (u : UniformTest b S K M H)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hadj : ∀ z ∈ K, ∀ v w, S z ((b.coeff z).M v) w = S z v ((b.coeff z).M w))
    (hΓ : ContDiff ℝ ∞ Γ) (hξ : ContDiff ℝ ∞ ξ) (hspeed : ContDiff ℝ ∞ speed)
    (smooth : ContDiff ℝ ∞ U) (periodic : ∀ i, Function.Periodic U (ax.period i))
    (eqn : RootEquation ax b A U₀ C U t₀ v) (inside : RootRange ax b U₀ C U t₀ v K) :
    CoreLaw ax b S (planeState ι l θ Γ ξ speed) A U₀ C U t₀ v := by
  refine ⟨smooth,periodic,?_⟩
  intro s ht z p x root pos
  have hq := inside s ht z p root pos
  have med := laws.medium u hs hadj hq
  obtain ⟨matrix,normalized,kernel⟩ := laws.near region hq
  exact ⟨⟨ax.fixed,ax.frame.2.1,ax.frame.2.2.2,eqn s ht z p root.1 root.2.1,
    matrix,normalized,kernel,med.regular.R,plane_zero ι l θ Γ ξ speed x,
    plane_spacing hΓ hξ hspeed ax.frame.2.2.2 ax.frame.2.2.1 x⟩,med⟩

end Cusp.StripNorm
