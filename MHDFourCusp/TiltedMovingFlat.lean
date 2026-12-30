import MHDFourCusp.TiltedMovingFlatCost

/-!
# The physical pencil on a fixed strip ending at the contact graph

All constants here are uniform in the choice of entrance perturbation,
trial, time and angle after the positive amplitude has been fixed.
The extra interior order controls variation of the tenth derivatives
of the differential of the packed state up to the last face.
-/
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 10100
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below slab openStrip closedStrip place attach)
open Collar (fixedEigen spectralBall)
open scoped ContDiff

theorem Budget.flat_all (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ C ≥ (0:ℝ), ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ τ₀ : ℝ, (∀ z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun y => t₀ + T y - τ₀) z‖ ≤ ε^16) →
      ∀ τ r' : ℝ, τ ≤ T 0/4 → r' ≤ r →
      let W := Roof.closedStrip (-r') r' τ
      let U := Roof.openStrip (-r') r' τ
      let Φ := Roof.attach T h.position
      let F := Roof.attach T h.field
      let dF := Roof.attach T (fderiv ℝ h.field)
      (ContDiffOn ℝ 11 Φ W ∧ ContDiffOn ℝ 11 F W ∧
        ∀ y ∈ W, ∀ j ≤ 11, ‖iteratedFDerivWithin ℝ j F W y‖ ≤ C ∧
          (1 ≤ j → ‖iteratedFDerivWithin ℝ j Φ W y‖ ≤ C)) ∧
      (ContDiffOn ℝ 10 dF W ∧ ContDiffOn ℝ 11 dF U ∧
        (∀ y ∈ W, ∀ j ≤ 10, ‖iteratedFDerivWithin ℝ j dF W y‖ ≤ C) ∧
        (∀ y ∈ U, ∀ j ≤ 11, ‖iteratedFDeriv ℝ j dF y‖ ≤ C)) := by
  obtain ⟨B,hB,price⟩ := w.field_bounds i
  obtain ⟨R,H,s⟩ := Collar.common_spectrum
  have tiny : ∀ᶠ ε : ℝ in 𝓝 0, (1+M)*ε < R :=
    (show ContinuousAt (fun ε : ℝ => (1+M)*ε) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa only [mul_zero] using s.pos)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,tiny.filter_mono nhdsWithin_le_nhds,
    price,w.near_arguments i M,w.bulk i hk] with ε he small cost near body
  obtain ⟨L,dc⟩ := row_cost i ε B s
  let K := (Nat.factorial 10:ℝ)*L*(max 1 B)^10
  have hl := dc.pos
  have hk' : 0 ≤ K := by unfold K; positivity
  let C := (Nat.factorial 11:ℝ)*max B K*(2:ℝ)^11
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row init τ₀ line τ r' short narrow W
  intro U Φ F dF
  have sub : W ⊆ closedStrip (a 0) (b 0) (T 0 / 4) := by
    intro y hy
    rw [left,right]
    exact ⟨⟨(neg_le_neg short).trans_lt hy.1.1,hy.1.2⟩,
      (neg_le_neg narrow).trans_lt hy.2.1,hy.2.2.trans_le narrow⟩
  have live (y) (hy : y ∈ U) : place T y ∈ below T (a 0) (b 0) :=
    Roof.place_mem h.floor (x := y) ⟨⟨(neg_le_neg short).trans_lt hy.1.1,hy.1.2⟩,
      (sub (Roof.open_sub_closed _ _ _ hy)).2⟩
  have spec (x) (hx : x ∈ below T (a 0) (b 0)) : pressureArgs (h.field x) ∈ spectralBall R :=
    s.contains (Metric.mem_closedBall.mpr ((near h started src init _ hx).trans small.le))
  obtain ⟨_,g,xreg,freg,dreg,_⟩ := body h started hr left right lo up src
  have dx : ContDiffOn ℝ 11 (attach T h.position) W := (Roof.back_smooth g xreg).mono sub
  have df : ContDiffOn ℝ 11 (attach T h.field) W := (Roof.back_smooth g freg).mono sub
  have dd : ContDiffOn ℝ 10 (attach T (fderiv ℝ h.field)) W :=
    (Roof.back_smooth (g.of_le (by decide)) dreg).mono sub
  have full := cost h started hr left right lo up
  have pos := h.position_cost started lo up g.continuous
    (fun v hv => (full _ hv).1) (fun v hv => (full _ hv).2) spec
    (show Products.Derivatives (rowDomain B R) 10 L (Lifted.row q₀.e) from by rw [row]; exact dc)
  have phase (y : X) := Roof.place_price g he line y
  have grp (y : X) : ContDiffAt ℝ 11 (place T) y := (Roof.place_smooth g).contDiffAt
  have two : 1 ≤ (2:ℝ) := by norm_num
  have mk := le_max_left B K
  have ml := le_max_right B K
  have mp := hB.trans mk
  have shift (y) (hy : y ∈ U) :
      ContDiffAt ℝ 11 (fderiv ℝ h.field) (place T y) :=
    (full _ (live _ hy)).1.fderiv_right (by decide)
  have charged (y) (hy : y ∈ U) (j : ℕ) (hj : j ≤ 11) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ h.field ∘ place T) y‖ ≤ C := by
    refine Roof.local_cost (N:=11) (grp y) (shift _ hy) mp two ?_ (phase y) j hj
    intro n hn
    rw [norm_iteratedFDeriv_fderiv]
    exact ((full _ (live _ hy)).2 _ (by omega)).trans mk
  constructor
  · refine ⟨dx,df,?_⟩
    intro y hy j hj
    have le : (j:WithTop ℕ∞) ≤ 11 := by exact_mod_cast hj
    constructor
    · refine Roof.strip_cost (df.of_le le) ?_ hy
      intro v hv
      have act := full _ (live v hv)
      exact Roof.local_cost (N:=11) (grp _) (act.1.of_le (by decide)) mp two
        (fun n hn => (act.2 _ (by omega)).trans mk) (phase v) j hj
    · intro low
      refine Roof.strip_cost (dx.of_le le) ?_ hy
      intro v hv
      have act := pos _ (live v hv)
      exact Roof.positive_cost (N:=11) (grp _) act.1 mp two
        (fun n hn top => (act.2 n hn top).trans ml) (phase v) j low hj
  · refine ⟨dd,?_,?_,?_⟩
    · intro y hy
      have same := Roof.attach_germ (fderiv ℝ h.field) T (x := y) hy.1.2
      exact (((shift y hy).comp y (grp y)).congr_of_eventuallyEq same).contDiffWithinAt
    · intro y hy j hj
      have le : (j:WithTop ℕ∞) ≤ 10 := by exact_mod_cast hj
      exact Roof.strip_cost (dd.of_le le) (fun v hv => charged v hv j (by omega)) hy
    · intro y hy j hj
      rw [Roof.deriv_germ (Roof.attach_germ (fderiv ℝ h.field) T (x := y) hy.1.2)]
      exact charged _ hy j hj


theorem Budget.flat_uniform (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ C ≥ (0:ℝ), ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ τ₀ : ℝ, (∀ z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun y => t₀ + T y - τ₀) z‖ ≤ ε^16) →
      ∀ τ r' : ℝ, τ ≤ T 0/4 → r' ≤ r →
      let W := Roof.closedStrip (-r') r' τ
      let Φ := Roof.attach T h.position
      let F := Roof.attach T h.field
      ContDiffOn ℝ 11 Φ W ∧ ContDiffOn ℝ 11 F W ∧
      ∀ y ∈ W, ∀ j ≤ 11, ‖iteratedFDerivWithin ℝ j F W y‖ ≤ C ∧
        (1 ≤ j → ‖iteratedFDerivWithin ℝ j Φ W y‖ ≤ C) := by
  filter_upwards [w.flat_all i hk M] with ε hε
  obtain ⟨C,hC,pay⟩ := hε
  refine ⟨C,hC,?_⟩
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row init τ₀ line τ r' short narrow
  exact (pay h started hr left right lo up src row init τ₀ line τ r' short narrow).1

theorem Budget.flat_jet_uniform (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ C ≥ (0:ℝ), ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ τ₀ : ℝ, (∀ z j, j ≤ 11 → ‖iteratedFDeriv ℝ j (fun y => t₀ + T y - τ₀) z‖ ≤ ε^16) →
      ∀ τ r' : ℝ, τ ≤ T 0/4 → r' ≤ r →
      let W := Roof.closedStrip (-r') r' τ
      let U := Roof.openStrip (-r') r' τ
      let dF := Roof.attach T (fderiv ℝ h.field)
      ContDiffOn ℝ 10 dF W ∧ ContDiffOn ℝ 11 dF U ∧
      (∀ y ∈ W, ∀ j ≤ 10, ‖iteratedFDerivWithin ℝ j dF W y‖ ≤ C) ∧
      (∀ y ∈ U, ∀ j ≤ 11, ‖iteratedFDeriv ℝ j dF y‖ ≤ C) := by
  filter_upwards [w.flat_all i hk M] with ε hε
  obtain ⟨C,hC,pay⟩ := hε
  refine ⟨C,hC,?_⟩
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row init τ₀ line τ r' short narrow
  exact (pay h started hr left right lo up src row init τ₀ line τ r' short narrow).2

#print axioms Budget.flat_all
#print axioms Budget.flat_uniform
#print axioms Budget.flat_jet_uniform
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

