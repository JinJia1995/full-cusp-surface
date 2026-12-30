import MHDFourCusp.EntranceOffTimeCurrent
import MHDFourCusp.EntranceOffTimeJoint

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- All time-column pieces of the other singleton enter the actual
state balance with strictly integrable losses. Only spatial letters
need the square root bound on the derivative of J. The time letter
is already absent from the sum. -/
theorem entrance_clock_other_joint_fine
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L K₀ K₁ K₂ B H₁ G A₁ : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hN : α.length = N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) (hA₁ : 0 ≤ A₁)
    (hform : ∀ y z, |A q (affineClock t d₀ g x) y z| ≤ A₁ * (‖y‖ * ‖z‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    PressureWord.Smooth q p → 0 ≤ H₁ →
    ‖slopeOp e (θ x)‖ ≤ K₀ →
    (∀ i ∈ α, i ≠ none → |step i (q.J ∘ F) x| ≤ H₁ * Real.sqrt (q.J p)) →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K₁ →
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₂ →
    (∀ i ∈ α, i ≠ none → ‖step i θ x‖ ≤ B) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let O := operator q.e ∘ z
    let P := entrancePressureOperator q t d₀ g
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    let X := frozenFineCLM (c q p)
    let S₀ := Finset.univ.erase (none : Index)
    let sp := α.count none • step none O x (spatialMask (W none)) +
      ∑ i ∈ S₀, α.count i • step i O x (spatialMask (W i))
    let E := g x • X (fine (sp - clockOther α P z x))
    let T := fun i : Index => G * (α.count i : ℝ) * ‖frozenFineCLM ((symbols e).coeff (θ x).1)‖
    let S := pulledScaledSize q F ε N m x
    let D₀ := 6*A₁*(Real.sqrt (L*StripNorm.testedCost M L)*S)
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
      ∑ i ∈ S₀.filter (fun i => i ∈ α),
        (m ^ (-(4/5 : ℝ)) * (D₀*((T i*H₁*K₀ + T i*K₂*B)*S)) +
          m ^ (-(3/10 : ℝ)) * (D₀*(T i*K₁*B*S))) := by
  intro F p z a θ hs hH₁ hK₀ hJd hK₁ hK₂ hB H V O P W X S₀ sp E T S D₀
  let e₀ := fun i : Index => g x • (-(α.count i : ℝ) •
      X (fine (step i P x (Pi.single none (pulledStateJet q F (none :: α.erase i) x)))))
  let v₀ := fun U : TestBlock => 2*A q p V.1 U.1 + ∑ j, 2*A q p (V.2 j) (U.2 j)
  let I := S₀.filter (fun i => i ∈ α)
  have hE : E = ∑ i ∈ S₀, e₀ i :=
    entrance_clock_other_fine_current q t d₀ g x α hs hq hg hi.self_of_nhds.1 ha
  have hE' : E = ∑ i ∈ I, e₀ i := by
    rw [hE]
    symm
    exact Finset.sum_filter_of_ne (fun i _ hne => by
      by_contra hn
      have h0 : α.count i = 0 := List.count_eq_zero_of_not_mem hn
      exact hne (by simp [e₀, h0]))
  have hsum (J : Finset Index) :
      v₀ (∑ i ∈ J, e₀ i) = ∑ i ∈ J, v₀ (e₀ i) := by
    induction J using Finset.induction_on with
    | empty => simp [v₀]
    | @insert i J hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change v₀ (e₀ i + ∑ j ∈ J, e₀ j) = _
      have hadd (u v : TestBlock) : v₀ (u+v) = v₀ u + v₀ v := by
        simp only [v₀, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
          mul_add, Finset.sum_add_distrib]
        ring
      rw [hadd,ih]
  change m ^ (2*power α) * |v₀ E| ≤ _
  rw [hE', hsum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.rpow_nonneg hm.le _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hI
  have iα := (Finset.mem_filter.mp hI).2
  have hi₀ : i ≠ none := (Finset.mem_erase.mp (Finset.mem_filter.mp hI).1).1
  exact entrance_offtime_joint_fine q t d₀ g x α i N m hm hmin hJ he he₁ heq hTest hK
    iα hN ht hv hi hq hg ha hr hG hA₁ hform hs hH₁ hK₀ (hJd _ iα hi₀) hK₁ hK₂ (hB _ iα hi₀)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_clock_other_joint_fine
