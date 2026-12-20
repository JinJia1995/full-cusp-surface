import Frame
import Normal

/-!
# Transverse traces of a graph

The time, label and transverse entries of the jet are mixed derivatives
of the perturbation, in the coordinates of Frame. The speed is taken on
the full graph. Restricting the fields to straight transverse lines then
supplies the curves in Normal.Trace. Only first derivatives at the base
point and local identities of the physical fields enter the proof.
-/

namespace Cusp.FromGraph

open Filter
open scoped Topology
noncomputable section

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (x v : D) (r : ℝ) : D := x + r • v

@[simp] theorem line_zero (x v : D) : line x v 0 = x := by simp [line]

theorem line_deriv (x v : D) : HasDerivAt (line x v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

/-- A one-letter mixed derivative is the derivative on the corresponding
coordinate line, with its given parametrization. -/
theorem along (e : κ → D) (k : κ) {x : D} {f : D → E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (f ∘ line x (e k)) (Chain.mixed e [k] f x) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x (e k)) (line_zero x (e k)).symm

/-- A projected reference component that vanishes locally makes no
contribution to the corresponding derivative of the perturbation. -/
theorem projected {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : κ → D) (k : κ) {x : D} {u v : D → E} (L : E →L[ℝ] F)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hz : ∀ᶠ z in 𝓝 x, L (v z) = 0) :
    L (Chain.mixed e [k] (u - v) x) = L (Chain.mixed e [k] u x) := by
  have eq : L ∘ (u - v) =ᶠ[𝓝 x] L ∘ u := by
    filter_upwards [hz] with z h
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, h, sub_zero]
  have hd := (L.hasFDerivAt.comp x (hu.sub hv).hasFDerivAt).congr_of_eventuallyEq eq.symm
  exact DFunLike.congr_fun (hd.unique (L.hasFDerivAt.comp x hu.hasFDerivAt)) (e k)

variable [Fintype ι]

/-- Differentiate the actual scalar σ as well as the graph components. -/
def jet (e : κ → D) (t a : κ) (y : ι → κ) (σ : D → ℝ)
    (u v : D → Frame.Q ι E) (x : D) : Normal.Jet ι E where
  t := Frame.H ι E (Chain.mixed e [t] (u - v) x)
  a := Frame.H ι E (Chain.mixed e [a] (u - v) x)
  y i := Frame.H ι E (Chain.mixed e [y i] (u - v) x)
  g i := Frame.G ι E (Chain.mixed e [y i] (u - v) x)
  σa := Chain.mixed e [a] σ x
  σy i := Chain.mixed e [y i] σ x

/-- Coefficient derivatives are identities on the graph variable Q,
before restriction to any time, label or transverse curve. The reference
spacing may vary and its derivative is not required to vanish. -/
structure Inputs (e : κ → D) (y : ι → κ)
    (c : Frame.Q ι E → Column.Coeff ι E) (m : Frame.Q ι E → Normal.Model ι E)
    (u v : D → Frame.Q ι E) (x : D) : Prop where
  graph : DifferentiableAt ℝ u x
  reference : DifferentiableAt ℝ v x
  plane : ∀ᶠ z in 𝓝 x, Frame.H ι E (v z) = 0 ∧ (Frame.G ι E (v z)).2 = 0
  transverse : ∀ i, (Chain.mixed e [y i] u x).1 = (m (u x)).W i
  matrix : DifferentiableAt ℝ (fun p => (c p).M) (u x)
  matrix_rule : ∀ w : Frame.Q ι E,
    fderiv ℝ (fun p => (c p).M) (u x) w =
      (m (u x)).MU w.1 - ∑ j, (Frame.G ι E w).2 j • (c (u x)).C j
  transport : ∀ j, DifferentiableAt ℝ (fun p => (c p).D j) (u x)
  transport_rule : ∀ j (w : Frame.Q ι E),
    fderiv ℝ (fun p => (c p).D j) (u x) w = (m (u x)).DU j w.1
  fields : ∀ᶠ z in 𝓝 x, (c (u z)).V = (Frame.H ι E (u z)).1 ∧
    (m (u z)).W = (Frame.H ι E (u z)).2
  label : ∀ᶠ z in 𝓝 x, (c (u z)).ℓ = (c (u x)).ℓ
  speed : ∀ᶠ z in 𝓝 x, (c (u z)).σ =
    -(c (u z)).ℓ ((c (u z)).M (c (u z)).V +
      ∑ j, (c (u z)).D j ((m (u z)).W j))

variable {e : κ → D} {y : ι → κ}
    {c : Frame.Q ι E → Column.Coeff ι E} {m : Frame.Q ι E → Normal.Model ι E}
    {u v : D → Frame.Q ι E} {x : D}

/-- The geometric slopes, unlike the reference spacing, vanish on the
reference plane. Only the slope projection is used in the chain rule. -/
theorem Inputs.slopes (h : Inputs e y c m u v x) (i : ι) :
    (Frame.G ι E (Chain.mixed e [y i] (u - v) x)).2 =
      (Frame.G ι E (Chain.mixed e [y i] u x)).2 :=
  projected e (y i) ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (Frame.G ι E))
    h.graph h.reference (h.plane.mono fun _ hz => hz.2)

/-- Restrict the physical matrices and the graph's V,W entries to the
line through x with tangent e (y i). -/
def curve (e : κ → D) (y : ι → κ) (c : Frame.Q ι E → Column.Coeff ι E)
    (u : D → Frame.Q ι E) (x : D) (i : ι) : Normal.Curve ι E where
  M r := (c (u (line x (e (y i)) r))).M
  D j r := (c (u (line x (e (y i)) r))).D j
  V r := (Frame.H ι E (u (line x (e (y i)) r))).1
  W j r := (Frame.H ι E (u (line x (e (y i)) r))).2 j

/-- The state entries of the jet are derivatives along the full graph. -/
theorem Inputs.state_deriv (h : Inputs e y c m u v x) (i : ι) :
    HasDerivAt (fun r => Frame.H ι E (u (line x (e (y i)) r)))
      (Frame.H ι E (Chain.mixed e [y i] (u - v) x)) 0 := by
  rw [projected e (y i) (Frame.H ι E) h.graph h.reference (h.plane.mono fun _ hz => hz.1)]
  exact (Frame.H ι E).hasFDerivAt.comp_hasDerivAt 0 (along e (y i) h.graph)

theorem Inputs.matrix_deriv (h : Inputs e y c m u v x) (i : ι) :
    HasDerivAt (curve e y c u x i).M
      ((m (u x)).MU ((m (u x)).W i) -
        ∑ j, (Frame.G ι E (Chain.mixed e [y i] (u - v) x)).2 j • (c (u x)).C j) 0 := by
  have hd := h.matrix.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along e (y i) h.graph)
    (show u x = (u ∘ line x (e (y i))) 0 by simp)
  rw [h.matrix_rule, h.transverse i] at hd
  rw [h.slopes i]
  exact hd

theorem Inputs.transport_deriv (h : Inputs e y c m u v x) (i j : ι) :
    HasDerivAt ((curve e y c u x i).D j)
      ((m (u x)).DU j ((m (u x)).W i)) 0 := by
  have hd := (h.transport j).hasFDerivAt.comp_hasDerivAt_of_eq 0 (along e (y i) h.graph)
    (show u x = (u ∘ line x (e (y i))) 0 by simp)
  rw [h.transport_rule, h.transverse i] at hd
  exact hd


/-- Freeze the label at x and use the coordinate projections of u. -/
def frozenSpeed (c : Frame.Q ι E → Column.Coeff ι E) (u : D → Frame.Q ι E)
    (x z : D) : ℝ :=
  -(c (u x)).ℓ ((c (u z)).M (Frame.H ι E (u z)).1 +
    ∑ j, (c (u z)).D j ((Frame.H ι E (u z)).2 j))

theorem Inputs.speed_eq (h : Inputs e y c m u v x) :
    (fun z => (c (u z)).σ) =ᶠ[𝓝 x] frozenSpeed c u x := by
  filter_upwards [h.fields, h.label, h.speed] with z hf hl hs
  rw [hs, hl, hf.1, hf.2, frozenSpeed]

theorem Inputs.speed_diff (h : Inputs e y c m u v x) :
    DifferentiableAt ℝ (frozenSpeed c u x) x := by
  have hV : DifferentiableAt ℝ (fun z => (Frame.H ι E (u z)).1) x :=
    h.graph.snd.snd.fst
  have hW (j : ι) : DifferentiableAt ℝ (fun z => (Frame.H ι E (u z)).2 j) x :=
    differentiableAt_pi.mp h.graph.snd.snd.snd j
  have hsum : DifferentiableAt ℝ (fun z => ∑ j, (c (u z)).D j ((Frame.H ι E (u z)).2 j)) x :=
    DifferentiableAt.sum fun j _ => ((h.transport j).comp x h.graph).clm_apply (hW j)
  have hg := ((h.matrix.comp x h.graph).clm_apply hV).add hsum
  exact ((c (u x)).ℓ.differentiableAt.comp x hg).neg

/-- The scalar differentiated in Normal.Trace is precisely the restriction
of the given σ to the transverse line, up to local equality. -/
theorem Inputs.speed_deriv (h : Inputs e y c m u v x) (i : ι) :
    deriv ((curve e y c u x i).speed (c (u x))) 0 =
      Chain.mixed e [y i] (fun z => (c (u z)).σ) x := by
  change deriv (frozenSpeed c u x ∘ line x (e (y i))) 0 =
    fderiv ℝ (fun z => (c (u z)).σ) x (e (y i))
  rw [h.speed_eq.fderiv_eq]
  exact (along e (y i) h.speed_diff).deriv

/-- The actual graph restrictions realize every field and derivative
required by the normal recovery argument. -/
theorem Inputs.trace (h : Inputs e y c m u v x) (t a : κ) (i : ι) :
    Normal.Trace (curve e y c u x i) (c (u x)) (m (u x))
      (jet e t a y (fun z => (c (u z)).σ) u v x) i := by
  have hf := h.fields.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_, h.matrix_deriv i, h.transport_deriv i, ?_, ?_, h.speed_deriv i⟩
  · simp [curve]
  · intro j
    simp [curve]
  · simpa only [curve, line_zero] using hf.1.symm
  · intro j
    simpa only [curve, line_zero] using congrFun hf.2.symm j
  · exact (ContinuousLinearMap.fst ℝ E (ι → E)).hasFDerivAt.comp_hasDerivAt 0
      (h.state_deriv i)
  · intro j
    let pr : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj j
    exact (pr.comp (ContinuousLinearMap.snd ℝ E (ι → E))).hasFDerivAt.comp_hasDerivAt 0
      (h.state_deriv i)

theorem Inputs.traces (h : Inputs e y c m u v x) (t a : κ) :
    ∃ b : ι → Normal.Curve ι E, ∀ i, Normal.Trace (b i) (c (u x)) (m (u x))
      (jet e t a y (fun z => (c (u z)).σ) u v x) i :=
  ⟨curve e y c u x, h.trace t a⟩

end
end Cusp.FromGraph
