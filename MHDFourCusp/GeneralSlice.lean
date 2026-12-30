import MHDFourCusp.GeneralGain
import MHDFourCusp.EntryTheorem

/-!
# The separated slice from arbitrary physical data

All six estimates are obtained on the same slice. The parameter
family, support radius, derivative order, crossing margin and
entrance time precede the smallness threshold. Below may end
before that time on part of the spatial line.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Set Topology Wall
open Bootstrap (amp J W Exterior)
open PlaneFlow (Below)
open PlaneRays (Background Entrance Profile α X)
open Entry (radius cost constant)
open scoped ContDiff

/-- The entry state is measured from its physical magnetic background. -/
structure Slice (T : ℝ → ℝ) (K : Set State) (U : Profile) (b : ℝ)
    (φ : ℝ → State) (N n : ℕ) (τ I A δ ε : ℝ) : Prop where
  bg : Background T U b K
  entry : Entrance K τ A δ
  state : ∀ z, Below T z → z.1 = τ → ‖U z - background b‖ ≤ I*ε
  outside : ∀ z, Below T z → z.1 = τ → Exterior (α U) A z →
    ∀ j m, m ≤ N → |spatial mhd j m U z| ≤ I*ε^n
  spacing : ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
    |J (X U) (α U) i z - 1| ≤ I*ε
  wave : ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
    |amp U (X U) (α U) i z - ε*deriv (projection b φ i) (α U i z)| ≤ I*ε^2
  profile : ∀ i a, |a| ≤ A → |deriv (projection b φ i) a| ≤ I
  weak : ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
    ∀ j, j ≠ i → ∀ m ≤ N, |W U (X U) (α U) i j m z| ≤ I*ε^n


variable {T : ℝ → ℝ} {K : Set State} {U : Profile}
  {b τ M C G ε δ A R : ℝ} {φ : ℝ → State} {N n : ℕ}

theorem Window.slice (h : Window T K U b φ R N τ M C ε) (co : StrongEstimate.Coeff K G)
    (e : Entrance K τ A δ) (hr : 0 ≤ R) (hn : 1 ≤ n) (ha : R * radius δ n < A) :
    Slice T K U b φ N n τ (constant M C G τ n) A δ ε := by
  let I := constant M C G τ n
  have bounds : M ≤ I ∧ (StrongEstimate.total G*(2*M)*τ + M) ≤ I ∧
      4*C*M*τ ≤ I ∧ ((4*C*M*τ)*(2*M) + C*(2*M)^2*τ + M) ≤ I ∧
      cost M C τ n ≤ I ∧ C*cost M C τ n ≤ I := by
    have hb : constant M C G τ n ≤ I := le_rfl
    unfold constant at hb
    simpa only [max_le_iff] using hb
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bounds
  have he := h.pos.le
  refine ⟨h.bg,e,?_,?_,?_,?_,?_,?_⟩
  · intro z hz ht
    exact (h.state co hz ht.le).trans (mul_le_mul_of_nonneg_right b₂ he)
  · intro z hz ht ext j m hm
    exact (h.exterior hr e.gap e.pos hn hz ht.le (ha.trans_le (ext j)) m hm).trans
      (mul_le_mul_of_nonneg_right b₅ (pow_nonneg he _))
  · intro z hz ht i _
    exact (h.spacing hz ht.le i).trans (mul_le_mul_of_nonneg_right b₃ he)
  · intro z hz ht i _
    exact (h.amplitude hz ht.le i).trans (mul_le_mul_of_nonneg_right b₄ (sq_nonneg _))
  · intro i a _
    have he := (h.jets i 0 (Nat.zero_le _) a).1
    rw [iteratedDeriv_zero] at he
    exact he.trans b₁
  · intro z hz ht i hi j hj m hm
    have est := h.incoming e hr hn ha hz ht hi hj m hm
    rw [← mul_assoc] at est
    exact est.trans (mul_le_mul_of_nonneg_right b₆ (pow_nonneg he _))


theorem slices_from_data {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0) (N : ℕ) (hn : 1 ≤ n)
    (hk : IsCompact K) (ho : K ⊆ oblique) (co : StrongEstimate.Coeff K G)
    (e : Entrance K τ A δ) (ha : R * radius δ n < A) :
    ∃ I > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Background T U (b p) K →
      (∀ x, 0 < T x) → (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      Slice T K U (b p) (φ p) N n τ I A δ ε := by
  obtain ⟨M,C,hm,_,hw⟩ := windows hb hc h hf hs N hk ho e.time_pos
  refine ⟨constant M C G τ n,hm.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hw] with ε he p T U hg ht h₀
  exact (he p T U hg ht h₀).slice co e hr hn ha

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.slices_from_data
