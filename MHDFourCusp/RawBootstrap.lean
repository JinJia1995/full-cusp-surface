import MHDFourCusp.PureTime

/-!
# The weak bootstrap from the original undifferentiated strong bounds

At a point on an i-strip we use only the three bounds for J, v and the
pure time derivatives of the foreign waves from `ip:bootstrap`.
The auxiliary constant H in the estimate for a commuted equation is
chosen by the proof. The choice is uniform in the label, the weak exponent
p and the size of the positive spacing.
-/
set_option autoImplicit false

namespace MHDFourCusp.WeakEstimate
open Set Filter Topology Wall MHD
open scoped ContDiff
noncomputable section

/-- The strip part of `ip:bootstrap`, in exactly the chart convention
used at a wall. The segment gives positivity of J separately. -/
structure RawStrip (i : Family) (U : Profile) (X : Point → ℝ) (q : Point)
    (N p : ℕ) (B ε : ℝ) : Prop where
  J0 : |Interaction.spacing X q| ≤ B
  v0 : |PlaneEquations.amplitude i U X q| ≤ B * ε
  W0 : ∀ j, j ≠ i → ∀ m ≤ N,
    |chartTime (w mhd j U ∘ Interaction.graph X) m q| ≤ B * ε^p

/-- Replace the coefficient and strong derivative estimates on a ray by
the original bootstrap. Only times strictly below the endpoint are used. -/
structure RawPrior (P : Track) (U : Profile) (b : ℝ) (K : Set State) (N p : ℕ)
    (I B L A δ ε : ℝ) : Prop extends Flow P U b K where
  length : P.b - P.a ≤ L/ε
  width : P.A = A
  margin : P.δ = δ
  initial : ∀ k, P.a ∈ P.region k → ∀ m ≤ N, |P.value mhd U m k P.a| ≤ I * ε^p
  outside : ∀ t ∈ P.region none, t < P.b → ∀ l k, k ≤ N →
    |spatial mhd l k U (P.z t)| ≤ B * ε^p
  inside : ∀ i, ∀ t ∈ P.region (some i), t < P.b →
    RawStrip i U (P.X i) (P.q i t) N p B ε

variable {P : Track} {U : Profile} {b : ℝ} {K : Set State} {N p m : ℕ}
variable {I B H L A δ ε : ℝ} {i : Family} {t : ℝ} {X : Point → ℝ} {q : Point}

def RawStrip.input (r : RawStrip i U X q N p B ε)
    (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p)
    (sol : PlaneEquations.SolutionAt b U (Interaction.graph X q))
    (ray : PlaneEquations.CharacteristicAt i U X q)
    (hu : ContDiffAt ℝ ∞ U (Interaction.graph X q))
    (hx : ContDiffAt ℝ ∞ X q) (hk : U (Interaction.graph X q) ∈ K) :
    PureTime.Input K N B where
  i := i
  U := U
  X := X
  q := q
  b := b
  ε := ε
  η := ε^p
  nonneg := pow_nonneg hε _
  small := by simpa using pow_le_pow_of_le_one hε hs hp
  upper := hs
  sol := sol
  ray := ray
  smoothU := hu
  smoothX := hx
  state := hk
  J0 := r.J0
  v0 := r.v0
  W0 := by
    intro j hj m hm
    rw [PlaneEquations.weak_eq hj, ← chart_time]
    exact r.W0 j hj m hm

def Flow.input (h : Flow P U b K) (ht : t ∈ P.region (some i))
    (raw : RawStrip i U (P.X i) (P.q i t) N p B ε)
    (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p) : PureTime.Input K N B :=
  raw.input hε hs hp
    (b := b) (by rw [Ray.physical_point ht.2.1 ht.1]; exact h.physical _ ht.1)
    (h.chart _ _ ht)
    (by rw [Ray.physical_point ht.2.1 ht.1]; exact (h.smooth _ ht.1).self_of_nhds)
    (h.chartSmooth _ _ ht)
    (by rw [Ray.physical_point ht.2.1 ht.1]; exact h.states _ ht.1)

/-- All differentiated strong and coefficient bounds in `Prior.inside`
now follow from the equations in the flow and the original three bounds. -/
theorem RawPrior.toPrior (h : RawPrior P U b K N p I B L A δ ε)
    (hB : 0 ≤ B) (hH : B ≤ H)
    (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p) :
    Prior P U b K N p I B H L A δ ε where
  toFlow := h.toFlow
  length := h.length
  width := h.width
  margin := h.margin
  initial := h.initial
  outside := h.outside
  inside := by
    intro i t ht htb
    let d := h.toFlow.input ht (h.inside i t ht htb) hε hs hp
    exact (hu d).strip hB hH P.j ht.2.1.symm

/-- Recovery of one label derivative along any crossing, through
time order N-1. The only denominator is the speed gap of the segment. -/
theorem RawPrior.recover (h : RawPrior P U b K N p I B L A δ ε)
    (hB : 0 ≤ B) (hH : B ≤ H)
    (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p)
    (ht : t ∈ P.region (some i)) (htb : t < P.b) (hm : m < N) :
    |Commuted.L (chartTime (w mhd P.j U ∘ Interaction.graph (P.X i)) m) (P.q i t)| ≤
      Commuted.recoveryCost H (Commuted.forcingCost N (Fintype.card Family) H) δ N * ε^p := by
  have st := (h.toPrior hB hH hu hε hs hp).inside i t ht htb
  have seg := P.segment i ht.2.1
  rw [h.margin] at seg
  have hg : δ ≤ |PlaneEquations.gap i P.j U (P.X i) (P.q i t)| := by
    rw [h.difference ht]
    have hd := (seg.gap t ht.1).trans (le_abs_self _)
    rwa [abs_mul,seg.sign,one_mul] at hd
  have recov := Commuted.StripAt.recover_order st (hB.trans hH) hε hs hp seg.gap_pos hg hm
  rw [PlaneEquations.weak_eq ht.2.1.symm, ← chart_time] at recov
  exact recov

/-- A uniform strict improvement in either representation, now under
the original bootstrap alone on the open past. The same threshold works
for every integer p ≥ 2 with the given entrance constant. -/
theorem raw_weak_bootstrap :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      ∀ (N : ℕ) (I B : ℝ), 0 ≤ I → lead N I < B →
      ∀ (L A δ : ℝ), 0 ≤ L → 0 < A → 0 < δ →
      ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ (p : ℕ) (ε b : ℝ) (U : Profile) (R : Set Track),
        2 ≤ p → 0 < ε → ε < ε₀ → Covered R →
        (∀ P ∈ R, RawPrior P U b (Metric.closedBall rest r) N p I B L A δ ε) →
        ∀ m ≤ N, ∀ P ∈ R, ∀ k, P.b ∈ P.region k →
          |P.value mhd U m k P.b| ≤ lead N I * ε^p + C * ε^(p+1) ∧
          |P.value mhd U m k P.b| < B * ε^p := by
  obtain ⟨r,hr,hsub,hN⟩ := weak_bootstrap
  refine ⟨r,hr,hsub,?_⟩
  intro N I B hi hb L A δ hl ha hd
  have hB : 0 ≤ B := le_trans (by unfold lead; positivity) hb.le
  obtain ⟨H,hH,hu⟩ := PureTime.uniform (isCompact_closedBall rest r) hsub hB N
  obtain ⟨C,ε₀,hC,h₀,hw⟩ := hN N I B hi hb H L A δ (hB.trans hH) hl ha hd
  refine ⟨C,min 1 ε₀,hC,lt_min zero_lt_one h₀,?_⟩
  intro p ε b U R hp hε hε' cover prior
  obtain ⟨hs,hε₀⟩ := lt_min_iff.mp hε'
  exact hw p ε b U R hp hε hε₀ cover
    (fun P hP => (prior P hP).toPrior hB hH hu hε.le hs.le (by omega))

end
end MHDFourCusp.WeakEstimate
