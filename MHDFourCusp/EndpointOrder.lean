import MHDFourCusp.PhysicalEndpoint

/-!
# The four plane endpoints for the explicit initial profile

The four witnesses are chosen from their physical formation theorems.
A single constant controls the two corrected locations and the label
shifts. The explicit ordering of the compression factors and the strict
spacelike inequalities at leading order give a positive margin, divided
by ε, for the actual times and positions.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.PlaneEndpoint
open Set Filter Topology Family Linearized PlaneEquations
open Localization.Profile
noncomputable section

variable {i j : Family} {b D δ r ε t c a x : ℝ} {U : Field} {X : Scalar}
variable {S : Set ℝ} {R : Set Point} {C T l p : Family → ℝ}

/-- The endpoint is on the same physical ray as the cubic critical
point. Its coordinate x is taken from the incoming trace. -/
structure Hit (i : Family) (b δ r ε t c : ℝ) (U : Field) (X : Scalar) (a x : ℝ) : Prop where
  singular : Singular U X a t x
  trace : ∃ (J' X' v' G' A' : FirstContact.Scalar) (z : State) (w : Family → ℝ),
    PastEq t (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A' ∧
    (timingData i).Tracks r t J' X' ∧
    (timingData i).Cusp δ r (genuine i rest) ε t c J' X' v' G' a ∧ X' t a = x ∧
    G' t a = genuine i z ∧ PlaneRate.Incoming i U X b a t z (v' t a) w

theorem Formation.hit (h : Formation i b D δ r ε t c S R U X) :
    ∃ a x, Hit i b δ r ε t c U X a x := by
  obtain ⟨J',X',v',G',A',a,z,w,hp,ht,_,hc,_,hg,hi,_,_,hs,_⟩ := h
  exact ⟨a,X' t a,hs,J',X',v',G',A',z,w,hp,ht,hc,rfl,hg,hi⟩

/-- The time-independent correction to the rescaled leading position
before allowing the time of the physical event to vary. -/
def offset (i : Family) := i.c * (timingData i).σ + (timingData i).ξ

theorem position_formula (i : Family) (ε : ℝ) :
    (timingData i).position ε = i.location/ε + offset i := by
  rw [position,timingData_c,time,offset,location]
  change i.c * (i.τ/ε + (timingData i).σ) + (timingData i).ξ = _
  ring

/-- Fix all constants before choosing the amplitude or the solution. -/
def cost (C : Family → ℝ) (i : Family) : ℝ :=
  (1+|i.c|)*|C i| + |(timingData i).σ| + |offset i|

def budget (C : Family → ℝ) : ℝ := 1 + ∑ i, cost C i

theorem cost_nonneg (C : Family → ℝ) (i : Family) : 0 ≤ cost C i := by
  unfold cost
  positivity

theorem budget_pos (C : Family → ℝ) : 0 < budget C :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => cost_nonneg C i)

theorem cost_le (C : Family → ℝ) (i : Family) : cost C i ≤ budget C :=
  (Finset.single_le_sum (f := cost C) (fun j _ => cost_nonneg C j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

structure Close (i : Family) (ε B t a x : ℝ) : Prop where
  time : |t - (i.τ/ε + (timingData i).σ)| ≤ B*ε
  position : |x - (i.location/ε + offset i)| ≤ B*ε
  moving : |x - (i.c*t + (timingData i).ξ)| ≤ B*ε
  label : |a - firstLabel i| ≤ B*ε
  shift : |a - (firstLabel i + ε*(timingData i).β)| ≤ B*ε^2
  scaled_time : |ε*t - i.τ| ≤ B*ε
  scaled_position : |ε*x - i.location| ≤ B*ε

private theorem scaled {s u z B : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (h : |s - (u/ε + z)| ≤ c*ε) (hc : |c| + |z| ≤ B) :
    |ε*s - u| ≤ B*ε := by
  have h₁ : c*ε ≤ |c| :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) he.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) he')
  have h₂ : |s-u/ε| ≤ B := by
    rw [show s-u/ε = (s-(u/ε+z))+z by ring]
    exact (abs_add_le _ _).trans ((add_le_add (h.trans h₁) le_rfl).trans hc)
  rw [show ε*s-u = (s-u/ε)*ε by rw [sub_mul,div_mul_cancel₀ _ he.ne',mul_comm],
    abs_mul,abs_of_pos he]
  exact mul_le_mul_of_nonneg_right h₂ he.le

theorem Hit.close (h : Hit i b δ r ε t (C i) U X a x) (he : 0 < ε) (he' : ε ≤ 1) :
    Close i ε (budget C) t a x := by
  obtain ⟨J',X',v',G',A',z,w,_,_,hc,hx,_⟩ := h.trace
  have h₀ := hc.location
  rw [hx] at h₀
  have ht : |t - (timingData i).time ε| ≤ C i*ε :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans h₀)
  have ha : |a - firstLabel i| ≤ C i*ε :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans h₀)
  have hp : |x - (timingData i).position ε| ≤ C i*ε :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans h₀
  have hb := cost_le C i
  rw [cost,add_mul,one_mul] at hb
  have hs := abs_nonneg (timingData i).σ
  have ho := abs_nonneg (offset i)
  have hm := mul_nonneg (abs_nonneg i.c) (abs_nonneg (C i))
  have hB : C i ≤ budget C := by linarith [le_abs_self (C i)]
  have hu := mul_le_mul_of_nonneg_right hB he.le
  have hp' := hp
  rw [position_formula] at hp'
  refine ⟨ht.trans hu,hp'.trans hu,?_,ha.trans hu,hc.shift.trans
    (mul_le_mul_of_nonneg_right hB (sq_nonneg _)),
    scaled he he' ht (by linarith),scaled he he' hp' (by linarith)⟩
  rw [show x - (i.c*t + (timingData i).ξ) =
    (x - (timingData i).position ε) - i.c * (t - (timingData i).time ε) by
      rw [position,timingData_c];ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add hp (mul_le_mul_of_nonneg_left ht (abs_nonneg _))).trans ?_
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (by
    linarith [le_abs_self (C i),mul_le_mul_of_nonneg_left (le_abs_self (C i)) (abs_nonneg i.c)])
      he.le

/-- For distinct indices take the smaller of the temporal gap and
the excess over twice that gap in space. The diagonal also reserves
a positive distance to the initial section. -/
def margin (q : Family × Family) :=
  if q.1 < q.2 then
    min (q.1.τ-q.2.τ) (q.2.location-q.1.location-2*(q.1.τ-q.2.τ))
  else q.1.τ

theorem margin_pos (q : Family × Family) : 0 < margin q := by
  unfold margin
  split_ifs with h
  · exact lt_min (sub_pos.mpr (τ_anti h)) (sub_pos.mpr (oriented h))
  · exact τ_pos _

private theorem inhabited_pairs : (Finset.univ : Finset (Family × Family)).Nonempty :=
  ⟨(rightFast,leftFast),Finset.mem_univ _⟩

def gap := Finset.univ.inf' inhabited_pairs margin / 2

theorem gap_pos : 0 < gap := by
  apply half_pos
  exact (Finset.lt_inf'_iff _).mpr fun q _ => margin_pos q

theorem gap_le (i j : Family) : 2*gap ≤ margin (i,j) := by
  unfold gap
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Finset.inf'_le margin (Finset.mem_univ (i,j))

/-- Both lower bounds have the physical scale 1/ε. The indices are
ordered by increasing wave speed, so the larger index occurs earlier. -/
structure Separated (ε : ℝ) (T p : Family → ℝ) : Prop where
  positive : 0 < ε
  start : ∀ i, gap/ε < T i
  delay : ∀ i j, i < j → gap/ε < T i - T j
  space : ∀ i j, i < j → 2*(T i-T j) + gap/ε < p j - p i

theorem Separated.time (h : Separated ε T p) : StrictAnti T := by
  intro i j hij
  exact sub_pos.mp ((div_pos gap_pos h.positive).trans (h.delay _ _ hij))

theorem Separated.order (h : Separated ε T p) :
    T rightFast < T rightSlow ∧ T rightSlow < T leftSlow ∧ T leftSlow < T leftFast :=
  ⟨h.time (by decide),h.time (by decide),h.time (by decide)⟩

theorem Separated.first (h : Separated ε T p) (hi : i ≠ rightFast) : T rightFast < T i := by
  apply h.time
  cases i <;> first | decide | contradiction

theorem Separated.spacelike (h : Separated ε T p) (hi : i ≠ j) :
    2*|T i-T j| + gap/ε < |p i-p j| := by
  rcases lt_or_gt_of_ne hi with hij|hji
  · rw [abs_of_pos (sub_pos.mpr (h.time hij)),abs_sub_comm (p i)]
    exact (h.space _ _ hij).trans_le (le_abs_self _)
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (h.time hji))]
    exact (h.space _ _ hji).trans_le (le_abs_self _)

theorem Separated.position (h : Separated ε T p) : StrictMono p := by
  intro i j hij
  have ht := sub_pos.mpr (h.time hij)
  have hg := div_pos gap_pos h.positive
  exact sub_pos.mp ((show 0 < 2*(T i-T j) + gap/ε by positivity).trans (h.space _ _ hij))

/-- It costs at most two errors in time and six in the spacelike
inequality. Work in the scaled coordinates until the last step. -/
theorem separate {B : ℝ} (he : 0 < ε) (hs : 6*(B*ε) < gap)
    (ht : ∀ i, |ε*T i-i.τ| ≤ B*ε) (hp : ∀ i, |ε*p i-i.location| ≤ B*ε) :
    Separated ε T p := by
  have hd (i j : Family) (h : i < j) :
      2*gap ≤ i.τ-j.τ ∧ 2*gap ≤ j.location-i.location-2*(i.τ-j.τ) := by
    simpa [margin,h,le_min_iff] using gap_le i j
  constructor
  · exact he
  · intro i
    have h : 2*gap ≤ i.τ := by simpa [margin] using gap_le i i
    rw [div_lt_iff₀ he]
    linarith only [h,hs,(abs_le.mp (ht i)).1,gap_pos]
  · intro i j hij
    rw [div_lt_iff₀ he]
    linarith only [(hd i j hij).1,hs,(abs_le.mp (ht i)).1,(abs_le.mp (ht j)).2,gap_pos]
  · intro i j hij
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ he]
    linarith only [(hd i j hij).2,hs,(abs_le.mp (ht i)).2,(abs_le.mp (ht j)).1,
      (abs_le.mp (hp i)).2,(abs_le.mp (hp j)).1]

/-- All assertions refer to the same choice of physical witnesses. -/
structure Four (ε : ℝ) (C T l p : Family → ℝ) : Prop where
  close : ∀ i, Close i ε (budget C) (T i) (l i) (p i)
  separation : Separated ε T p

theorem four_hits (C : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b δ r (T : Family → ℝ) (U : Family → Field)
      (X : Family → Scalar) (l p : Family → ℝ),
      (∀ i, Hit i b δ r ε (T i) (C i) (U i) (X i) (l i) (p i)) → Four ε C T l p := by
  have h : ContinuousAt (fun ε : ℝ => 6*(budget C*ε)) 0 := by fun_prop
  have hm := h.eventually (gt_mem_nhds (show 6*(budget C*0) < gap by simpa using gap_pos))
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one]
    with ε hε he b δ r T U X l p hh
  have hc (i) := (hh i).close he.1 he.2.le
  exact ⟨hc,separate he.1 hε (fun i => (hc i).scaled_time) (fun i => (hc i).scaled_position)⟩

theorem four_formations (C : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b D δ r S (T : Family → ℝ) (R : Family → Set Point)
      (U : Family → Field) (X : Family → Scalar),
      (∀ i, Formation i b D δ r ε (T i) (C i) S (R i) (U i) (X i)) →
      ∃ l p : Family → ℝ, Four ε C T l p ∧
        ∀ i, Hit i b δ r ε (T i) (C i) (U i) (X i) (l i) (p i) := by
  filter_upwards [four_hits C] with ε he b D δ r S T R U X hf
  choose l p h using fun i => (hf i).hit
  exact ⟨l,p,he b δ r T U X l p h,h⟩

/-- Starting from the four regular regions one obtains the formations,
their physical locations and their relative order with one threshold. -/
theorem ordered_endpoints (hS : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ i, firstLabel i ∈ S) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∃ C : Family → ℝ, (∀ i, 0 < C i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ b (T : Family → ℝ) (K : Family → Set State) (R : Family → Set Point)
        (U : Family → Field) (X : Family → Scalar),
        (∀ i, Regular i b D δ r ε (T i) (K i) S (R i) (U i) (X i)) →
        (∀ i, Formation i b D δ r ε (T i) (C i) S (R i) (U i) (X i)) ∧
        ∃ l p : Family → ℝ, Four ε C T l p ∧
          ∀ i, Hit i b δ r ε (T i) (C i) (U i) (X i) (l i) (p i) := by
  obtain ⟨r₀,h₀,h⟩ := four_endpoints hS hv hm hD hδ
  refine ⟨r₀,h₀,?_⟩
  intro r hr hr'
  obtain ⟨C,hC,hf⟩ := h r hr hr'
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,four_formations C] with ε he ho b T K R U X hreg
  have e (i) := he i _ _ _ _ _ _ (hreg i)
  exact ⟨e,ho b D δ r S T R U X e⟩

end
end MHDFourCusp.MHD.PlaneEndpoint
