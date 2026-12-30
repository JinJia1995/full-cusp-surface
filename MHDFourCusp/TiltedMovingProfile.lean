import MHDFourCusp.TiltedMovingPosition

/-!
# Position, state and geometry of the selected contact graph

The placement is the longitudinal coordinate of the same physical
point returned by the supporting history. The field is the full
compressed state with its geometry and residual, evaluated on
that same label by a strict one-sided physical trace.
-/
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7100
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (terminal inset slab below)
open MaterialShrink (normalUnits normalUnits_upper)
open scoped ContDiff

variable {ε t₀ κ r k : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {w : Budget}
    {z : Angles} {T : Angles → ℝ} {Y : Angles → Point}

theorem Budget.final_range (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      (y : Icc a b) (Z : Q),
      Tendsto (fun s => state d.q (d.F (atLabel s y))) (𝓝[<] d.T) (𝓝 Z) →
      ‖Z - state d.q (d.F (atLabel 0 y))‖ ≤ ε^5 ∧ (symbols d.q.e).RegularAt Z := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    packed_last (X := State) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      w.E w.Δ w.area w.B₀ w.J₀ w.hΔ w.ha w.hB i] with ε he pack
  intro P u q₀ t₀ a b g d y Z limit
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  obtain ⟨_,_,jets⟩ := pack a b d.sub d.sides width d.area 0 d.T d.N
    (state d.q ∘ d.F) (fun β => jet β (d.q.Φ ∘ d.F)) d.S d.pos d.order d.low
    (fun s hs y => ⟨(d.data s hs y).1.valid.positive,(d.data s hs y).2.2.2.1⟩)
    (fun y => ⟨d.cap y,d.rate y⟩) d.jets d.paid d.upper
    (fun short => d.restart (by simpa only [zero_add] using short))
  obtain ⟨U,_,l,_,price⟩ := jets [] (by simp)
  have e : Z = U y := tendsto_nhds_unique limit (l.tendsto_at y)
  have close : ‖Z - state d.q (d.F (atLabel 0 y))‖ ≤ ε^5 := by rw [e]; exact price y
  have small : dist (normalUnits ε Z) (normalUnits ε (state d.q (d.F (atLabel 0 y)))) ≤ ε^4 := by
    rw [dist_eq_norm,← map_sub]
    apply le_of_mul_le_mul_left _ he.1
    exact (normalUnits_upper he.1 he.2.le _).trans (close.trans_eq (by ring))
  obtain ⟨_,_,spec,mem⟩ := physical_range he.1.ne' d.reg
  rw [← d.scaled] at spec
  exact ⟨close,spec _ (mem _ (d.balls y (Metric.mem_closedBall.mpr small)))⟩

/-- A single terminal profile on the full angular plane, including its
longitudinal primitive, excludes any dependence on local choices of
representatives or charts. -/
theorem Budget.profile_jet (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ContDiff ℝ 10 h.label ∧ ContDiff ℝ 11 T ∧
      ContDiffOn ℝ 11 (terminal T h.field) (slab (a 0) (b 0)) ∧
      ContDiffOn ℝ 11 (terminal T h.position) (slab (a 0) (b 0)) ∧
      ContDiff ℝ 10 (fun z => terminal T h.field (z,h.label z)) ∧
      ContDiff ℝ 10 (fun z => PressureRows.label (Y z)) ∧
      ∀ x ∈ slab (a 0) (b 0), HasFDerivAt (terminal T h.position)
        ((Lifted.row q₀.e (terminal T h.field x)).comp (fderiv ℝ (Roof.graph T) x)) x := by
  obtain ⟨C,_,price⟩ := w.field_bounds i
  filter_upwards [price,w.time_regular i hk,w.final_range i] with ε cost clock range
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src
  obtain ⟨label,reg,_⟩ := clock h hr left right lo up src
  have pay := cost h started hr left right lo up
  have sm (v) (hv : v ∈ below T (a 0) (b 0)) := (pay v hv).1
  have bound (v) (hv : v ∈ below T (a 0) (b 0)) := (pay v hv).2
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have field : ContDiffOn ℝ 11 (terminal T h.field) (slab (a 0) (b 0)) :=
    Roof.terminal_smooth 11 hτ h.floor reg sm bound
  have first (v) (hv : v ∈ below T (a 0) (b 0)) : ‖fderiv ℝ h.field v‖ ≤ C := by
    have c := bound v hv (0+1) (by decide)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at c
  have close := (Roof.uniform hτ h.floor sm first).1
  have actual (x) (hx : x ∈ slab (a 0) (b 0)) :
      Tendsto (fun r => h.position (inset T r x)) (𝓝[<] 0) (𝓝 (terminal T h.position x)) ∧
        (symbols q₀.e).RegularAt (terminal T h.field x) := by
    obtain ⟨y,lab,phase⟩ := angle_label_at lo up
      (show x.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hx) x.1
    obtain ⟨W,Z,R,H,tr⟩ := (h.sheet x.1).dynamics.cusp
    rw [h.chart,h.map,h.time] at tr
    obtain ⟨_,read,lim⟩ := h.terminal_matches started x.1 phase tr
    have check := (range (h.trial x.1) y (Z y) (tr.packed.tendsto_at y)).2
    rw [(h.trial x.1).row,← read,lab] at check
    rw [lab] at lim
    exact ⟨lim,check⟩
  have pos : ContDiffOn ℝ 11 (terminal T h.position) (slab (a 0) (b 0)) :=
    Roof.primitive_smooth 10 hτ h.floor reg
      (fun v hv => h.position_deriv started lo up reg.continuous hv)
      (fun x hx => (actual x hx).1) close (field.of_le (by decide))
      (fun x hx => (Lifted.row_smooth (actual x hx).2).of_le (by decide))
  refine ⟨label,reg,field,pos,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    have mem : (z,h.label z) ∈ slab (a 0) (b 0) := h.label_inside z
    have e : ContDiffAt ℝ 10 (fun z => (z,h.label z)) z :=
      contDiffAt_id.prodMk label.contDiffAt
    exact (((field.of_le (by decide : (10:WithTop ℕ∞) ≤ 11)) _ mem).contDiffAt
      ((Roof.open_slab _ _).mem_nhds mem)).comp (f := fun z => (z,h.label z)) z e
  · rw [← funext (h.terminal_position started),contDiff_iff_contDiffAt]
    intro z
    have mem : (z,h.label z) ∈ slab (a 0) (b 0) := h.label_inside z
    have e : ContDiffAt ℝ 10 (fun z => (z,h.label z)) z :=
      contDiffAt_id.prodMk label.contDiffAt
    exact (((pos.of_le (by decide : (10:WithTop ℕ∞) ≤ 11)) _ mem).contDiffAt
      ((Roof.open_slab _ _).mem_nhds mem)).comp (f := fun z => (z,h.label z)) z e

  · intro x hx
    exact Roof.primitive_deriv hτ h.floor (reg.of_le (by decide))
      (fun v hv => h.position_deriv started lo up reg.continuous hv)
      (fun x hx => (actual x hx).1) close field.continuousOn hx
      (Lifted.row_smooth (actual x hx).2).continuousAt

theorem Budget.profile_regular (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ContDiff ℝ 10 h.label ∧ ContDiff ℝ 11 T ∧
      ContDiffOn ℝ 11 (terminal T h.field) (slab (a 0) (b 0)) ∧
      ContDiffOn ℝ 11 (terminal T h.position) (slab (a 0) (b 0)) ∧
      ContDiff ℝ 10 (fun z => terminal T h.field (z,h.label z)) ∧
      ContDiff ℝ 10 (fun z => PressureRows.label (Y z)) := by
  filter_upwards [w.profile_jet i hk] with ε give
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src
  obtain ⟨l,t,f,p,j,x,_⟩ := give h started hr left right lo up src
  exact ⟨l,t,f,p,j,x⟩

#print axioms Budget.profile_jet
#print axioms Budget.final_range
#print axioms Budget.profile_regular
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
