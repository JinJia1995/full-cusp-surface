import FullCuspGraphBound
import FullCuspInputs

/-!
# Rank-one limit of the full space-time differential

Fix the transverse position. One cut realizes the entire incoming
column, up to its own contact. Its reflected position and state are
differentiable across that contact in amplitude coordinates.

A displacement d in physical space-time has a part at fixed label,
with time and transverse components taken from d. Its remaining
longitudinal displacement must be divided by the spacing to obtain
the label displacement. Multiplying the chain rule by the spacing
therefore leaves an identity valid without any division. At contact
only the longitudinal correction survives. Substitution in the
physical equation gives the characteristic eigenpair.
-/

namespace Cusp.FullAtlas.Chart
open Cartesian Set Filter FullMixed
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Space 2 → E} {T : Y 2 → ℝ} (g : Chart U T)

/-- Product convergence allows the label to approach the center
independently of the time along the chosen transverse line. -/
def incoming (y : Y 2) : Filter (ℝ × ℝ) :=
  (𝓝[<] T y) ×ˢ (𝓝 (g.center y))

def physicalPoint (y : Y 2) (z : ℝ × ℝ) : Space 2 :=
  event z.1 (g.P 0 z.1 y z.2) y

def scaledColumn (y : Y 2) (d : Space 2) (z : ℝ × ℝ) : E :=
  g.P 1 z.1 y z.2 • fderiv ℝ U (g.physicalPoint y z) d

def conormal (v : ℝ) (K : Y 2) (d : Space 2) : ℝ :=
  d (some 0) - v*d none - ∑ i, K i * d (some i.succ)

/-- The unit longitudinal component fixes the scaling of the conormal.
The amplitude normalization fixes that of its state vector. -/
def ContactRank (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (y : Y 2) : Prop :=
  let u := g.Q 0 (T y) y (g.center y)
  let r := g.Q 1 (T y) y (g.center y)
  ∃ (v : ℝ) (K : Y 2), g.ℓ r = 1 ∧
    A u r - (∑ i, K i • D i u r) = v • r ∧
    ∀ d : Space 2, Tendsto (g.scaledColumn y d) (g.incoming y) (𝓝 (conormal v K d • r))

def fixedLabel (d : Space 2) : Coord := (d none,transverse d,0)

def tangent (i : Fin 2) : Coord := (0,Pi.single i 1,0)

def velocity (L : Coord →L[ℝ] ℝ) : ℝ := L (1,0)

def slopes (L : Coord →L[ℝ] ℝ) : Y 2 := fun i => L (tangent i)

theorem conormal_eq (L : Coord →L[ℝ] ℝ) (d : Space 2) :
    conormal (velocity L) (slopes L) d = d (some 0) - L (fixedLabel d) := by
  have eq : fixedLabel d = d none • ((1,0) : Coord) +
      (d (some (0 : Fin 2).succ)) • tangent 0 + (d (some (1 : Fin 2).succ)) • tangent 1 := by
    ext i
    · simp [fixedLabel,tangent]
    · fin_cases i <;> simp [fixedLabel,tangent,transverse,Pi.single_apply]
    · simp [fixedLabel,tangent]
  rw [eq,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,conormal,velocity,slopes,Fin.sum_univ_two]
  ring

theorem event_along (x : Coord) (d : Space 2) (X : Coord → ℝ) (r : ℝ) :
    event (x + r • fixedLabel d).1 (X (x + r • fixedLabel d))
        (x + r • fixedLabel d).2.1 =
      event x.1 (X x) x.2.1 + r • d +
        (X (x + r • fixedLabel d) - X x - r*d (some 0)) • e (some 0) := by
  ext j
  cases j with
  | none => simp [event,fixedLabel,e,liftY]
  | some j =>
    cases j using Fin.cases with
    | zero =>
      simp [event,e,liftY]
    | succ i => simp [event,fixedLabel,e,liftY,transverse]

theorem graph_chain {X : Coord → ℝ} {Q : Coord → E} {x : Coord}
    (hX : DifferentiableAt ℝ X x) (hQ : DifferentiableAt ℝ Q x)
    (hU : DifferentiableAt ℝ U (event x.1 (X x) x.2.1))
    (eq : ∀ᶠ z in 𝓝 x, U (event z.1 (X z) z.2.1) = Q z) (d : Space 2) :
    fderiv ℝ U (event x.1 (X x) x.2.1) d +
      (fderiv ℝ X x (fixedLabel d) - d (some 0)) •
        fderiv ℝ U (event x.1 (X x) x.2.1) (e (some 0)) =
      fderiv ℝ Q x (fixedLabel d) := by
  let line := fun r : ℝ => x + r • fixedLabel d
  have zero : line 0 = x := by simp [line]
  have path : HasDerivAt line (fixedLabel d) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (fixedLabel d)).const_add x
  have p := hX.hasFDerivAt.comp_hasDerivAt_of_eq 0 path zero.symm
  have q := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 path zero.symm
  let point := fun r => event (line r).1 (X (line r)) (line r).2.1
  have dh : HasDerivAt point
      (d + (fderiv ℝ X x (fixedLabel d) - d (some 0)) • e (some 0)) 0 := by
    have lt := ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (event x.1 (X x) x.2.1)
    have corr := ((p.sub_const (X x)).sub ((hasDerivAt_id' (0:ℝ)).mul_const
      (d (some 0)))).smul_const (e (n := 2) (some 0))
    apply HasDerivAt.congr_of_eventuallyEq _ (Filter.Eventually.of_forall (event_along x d X))
    simpa only [one_smul,one_mul] using lt.add corr
  have hu := hU.hasFDerivAt.comp_hasDerivAt_of_eq 0 dh (by simp [point,zero])
  rw [map_add,map_smul] at hu
  exact hu.unique (q.congr_of_eventuallyEq
    ((show Tendsto line (𝓝 0) (𝓝 x) by simpa [zero] using path.continuousAt.tendsto).eventually eq))

/-- These are local conditions on a single cut. In particular the germ
only refers to the open part of the chart. -/
structure LiftAlong (y : Y 2) (X : Coord → ℝ) (Q : Coord → E) : Prop where
  pos : ContDiffAt ℝ 1 X (T y,y,g.center y)
  state : ContDiffAt ℝ 1 Q (T y,y,g.center y)
  value : ∀ t ∈ Ioo (T y-g.d) (T y), ∀ a ∈ Ioo (-g.R) g.R,
    X (t,y,a) = g.P 0 t y a
  actual : ∀ t ∈ Ioo (T y-g.d) (T y), ∀ a ∈ Ioo (-g.R) g.R,
    ∀ᶠ z in 𝓝 ((t,y,a) : Coord), U (event z.1 (X z) z.2.1) = Q z

theorem incoming_time (y : Y 2) :
    Tendsto Prod.fst (g.incoming y) (𝓝[<] T y) := tendsto_fst

theorem incoming_label (y : Y 2) :
    Tendsto Prod.snd (g.incoming y) (𝓝 (g.center y)) := tendsto_snd

theorem incoming_coord (y : Y 2) :
    Tendsto (fun z : ℝ × ℝ => (z.1,y,z.2)) (g.incoming y) (𝓝 (T y,y,g.center y)) :=
  ((g.incoming_time y).mono_right nhdsWithin_le_nhds).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (g.incoming_label y))

theorem incoming_inside (y : Y 2) :
    ∀ᶠ z in g.incoming y, z.1 ∈ Ioo (T y-g.d) (T y) ∧ z.2 ∈ Ioo (-g.R) g.R :=
  ((g.incoming_time y).eventually (Ioo_mem_nhdsLT (sub_lt_self _ g.depth))).and
    ((g.incoming_label y).eventually (isOpen_Ioo.mem_nhds (g.inside y)))

theorem incoming_J (y : Y 2) :
    Tendsto (fun z : ℝ × ℝ => g.P 1 z.1 y z.2) (g.incoming y) (𝓝 0) := by
  rw [← g.zero y]
  exact ((g.cP 1 (by decide)).continuousAt.tendsto.comp (g.incoming_coord y))

theorem incoming_state (y : Y 2) :
    Tendsto (fun z : ℝ × ℝ => U (g.physicalPoint y z)) (g.incoming y)
      (𝓝 (g.Q 0 (T y) y (g.center y))) := by
  refine ((g.cQ 0 (by decide)).continuousAt.tendsto.comp (g.incoming_coord y)).congr' ?_
  filter_upwards [g.incoming_inside y] with z hz
  exact (g.actual y _ hz.1 _ hz.2).symm

theorem scaled_identity {y : Y 2} {X : Coord → ℝ} {Q : Coord → E}
    (h : g.LiftAlong y X Q) (d : Space 2) {z : ℝ × ℝ}
    (ht : z.1 ∈ Ioo (T y-g.d) (T y)) (ha : z.2 ∈ Ioo (-g.R) g.R)
    (hx : DifferentiableAt ℝ X (z.1,y,z.2)) (hq : DifferentiableAt ℝ Q (z.1,y,z.2)) :
    g.scaledColumn y d z =
      g.P 1 z.1 y z.2 • fderiv ℝ Q (z.1,y,z.2) (fixedLabel d) +
      (d (some 0) - fderiv ℝ X (z.1,y,z.2) (fixedLabel d)) • g.Q 1 z.1 y z.2 := by
  have hu : DifferentiableAt ℝ U (event z.1 (X (z.1,y,z.2)) y) := by
    rw [h.value _ ht _ ha]
    exact g.regular y _ ht _ ha
  have step := graph_chain hx hq hu (h.actual _ ht _ ha) d
  simp only [h.value _ ht _ ha] at step
  have axial := g.axial y _ ht _ ha
  unfold Chain.directional at axial
  unfold scaledColumn physicalPoint
  rw [← step,smul_add,smul_comm (g.P 1 z.1 y z.2) (_-_ : ℝ),axial,← neg_sub,neg_smul]
  abel

theorem limEval {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter (ℝ × ℝ)}
    {f : ℝ × ℝ → Z →L[ℝ] F} {x : ℝ × ℝ → Z} {L : Z →L[ℝ] F} {w : Z}
    (hf : Tendsto f l (𝓝 L)) (hx : Tendsto x l (𝓝 w)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (L w)) := by
  have eval : Continuous (fun p : (Z →L[ℝ] F) × Z => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (eval.tendsto _).comp (hf.prodMk_nhds hx)

theorem scaled_limit {y : Y 2} {X : Coord → ℝ} {Q : Coord → E}
    (h : g.LiftAlong y X Q) (d : Space 2) :
    let L := fderiv ℝ X (T y,y,g.center y)
    Tendsto (g.scaledColumn y d) (g.incoming y)
      (𝓝 (conormal (velocity L) (slopes L) d • g.Q 1 (T y) y (g.center y))) := by
  dsimp only
  rw [conormal_eq]
  have xp := (h.pos.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp (g.incoming_coord y)
  have qp := (h.state.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp (g.incoming_coord y)
  have xp' := limEval xp (tendsto_const_nhds (x := fixedLabel d))
  have qp' := limEval qp (tendsto_const_nhds (x := fixedLabel d))
  have r := (g.cQ 1 (by decide)).continuousAt.tendsto.comp (g.incoming_coord y)
  have lim := ((g.incoming_J y).smul qp').add
    (((tendsto_const_nhds (x := d (some 0))).sub xp').smul r)
  rw [zero_smul,zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [g.incoming_inside y,(g.incoming_coord y).eventually (h.pos.eventually (by simp)),
    (g.incoming_coord y).eventually (h.state.eventually (by simp))] with z hz hx hq
  exact (g.scaled_identity h d hz.1 hz.2 (hx.differentiableAt le_rfl)
    (hq.differentiableAt le_rfl)).symm

@[simp] theorem conormal_time (v : ℝ) (K : Y 2) :
    conormal v K (e none) = -v := by simp [conormal,e]

@[simp] theorem conormal_axial (v : ℝ) (K : Y 2) :
    conormal v K (e (some 0)) = 1 := by simp [conormal,e]

@[simp] theorem conormal_angle (v : ℝ) (K : Y 2) (i : Fin 2) :
    conormal v K (e (some i.succ)) = -K i := by
  fin_cases i <;> simp [conormal,e,Fin.sum_univ_two,Pi.single_apply]

theorem characteristic {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
    {y : Y 2} {v : ℝ} {K : Y 2} {r : E}
    (lim : ∀ d, Tendsto (g.scaledColumn y d) (g.incoming y) (𝓝 (conormal v K d • r)))
    (pde : ∀ᶠ z in g.incoming y, equation A D U (g.physicalPoint y z))
    (hA : ContinuousAt A (g.Q 0 (T y) y (g.center y)))
    (hD : ∀ i, ContinuousAt (D i) (g.Q 0 (T y) y (g.center y))) :
    let u := g.Q 0 (T y) y (g.center y)
    A u r - (∑ i, K i • D i u r) = v • r := by
  haveI : (g.incoming y).NeBot := by unfold incoming; infer_instance
  have axial := limEval (hA.tendsto.comp (g.incoming_state y)) (lim (e (some 0)))
  have terms := tendsto_finset_sum Finset.univ (fun i _ =>
    limEval ((hD i).tendsto.comp (g.incoming_state y)) (lim (e (some i.succ))))
  have eq := ((lim (e none)).add axial).add terms
  have zero := tendsto_nhds_unique_of_eventuallyEq eq
    (tendsto_const_nhds (x := (0:E))) (by
      filter_upwards [pde] with z hz
      unfold equation at hz
      have h := congrArg (fun u => g.P 1 z.1 y z.2 • u) hz
      simp only [smul_add,Finset.smul_sum,smul_zero] at h
      simp only [Pi.add_apply,Function.comp_apply,scaledColumn,map_smul]
      exact h)
  simp only [conormal_time,conormal_axial,conormal_angle,neg_smul,one_smul,map_neg,map_smul,
    Finset.sum_neg_distrib] at zero
  dsimp only
  exact sub_eq_zero.mp (by convert zero using 1; abel)

theorem contact_rank {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
    {y : Y 2} {X : Coord → ℝ} {Q : Coord → E}
    (h : g.LiftAlong y X Q)
    (pde : ∀ᶠ z in g.incoming y, equation A D U (g.physicalPoint y z))
    (hA : ContinuousAt A (g.Q 0 (T y) y (g.center y)))
    (hD : ∀ i, ContinuousAt (D i) (g.Q 0 (T y) y (g.center y))) :
    g.ContactRank A D y :=
  ⟨_,_,g.normalization y _ (g.topMem y) _ (g.inside y),
    g.characteristic (g.scaled_limit h) pde hA hD,g.scaled_limit h⟩

end
end Cusp.FullAtlas.Chart

namespace Cusp.FullClock
open Set Cartesian Filter FullCurrent FullAtlas FullAtlas.Cuts SimpleWave Branch FullMixed JetCalc
open scoped Topology ContDiff
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)

def Qphys (x : Coord) : E :=
  FullShear.Aug.physical ((reflectedGraph m ∘ tilted i.d) x).1.1

set_option maxHeartbeats 650000 in
theorem Qphys_eq
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) : c.Qphys m (t,y,a) = c.Q m 0 t y a := by
  have hn := c.native_closed hτ hT narrow y t ht
  unfold Q entry
  rw [c.coord_eq t y a (Ioc_subset_Icc_self hn)]
  change FullShear.Aug.physical (reflectedGraph m (t/(1+i.d y),y,a)).1.1 =
    FullShear.Aug.physical (liftJet m [] (t/(1+i.d y),y,a)).1.1
  rw [reflectedGraph_value m hn y a]

end Cut

variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
    {k : Cuts (Parameter δ) 2 E}

theorem Matches.law (M : Matches b c m k.toSeparate) (i : Parameter δ) :
    Overlap.Classical A D b.K (k.H i) (k.U i) := by
  rw [M.top,M.field]
  exact (c i).asClassical

theorem Matches.liftAlong (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (h : k.Covered) (y : Plane) :
    (chart h).LiftAlong y ((c (pick h y)).Pphys (m (pick h y)))
      ((c (pick h y)).Qphys (m (pick h y))) := by
  let i := pick h y
  obtain ⟨_,_,test⟩ := b.graph_bound hτ hT
  have hr := (chart h).inside y
  have top : T h y ∈ Icc k.b (k.H i y) := ⟨(k.high' i y).le,le_rfl⟩
  have reg := (test (c i) (m i) narrow y _ (M.ambient y i _ top) _
    (M.inside hr)).1.of_le (show (1 : WithTop ℕ∞) ≤ 12 by norm_num)
  refine ⟨reg.snd,(FullShear.Aug.physical (E := E) (W := W)).contDiff.contDiffAt.comp _ reg.fst.fst,?_,?_⟩
  · intro t ht a ha
    have hh := Ioo_subset_Icc_self (late h y t ht)
    change _ = Cuts.pos h 0 t y a
    rw [pos_eq h 0 y t hh a (Ioo_subset_Icc_self ha), M.pos]
    exact (c i).Pphys_eq (m i) hτ hT narrow y t (M.ambient y i t hh) a
  · intro t ht a ha
    have hh : t ∈ Ioo k.b (k.H i y) := late h y t ht
    have op : IsOpen {z : Coord | z.1 < k.H i z.2.1} :=
      isOpen_lt continuous_fst ((k.cH i).comp (continuous_fst.comp continuous_snd))
    filter_upwards [op.mem_nhds (show (t,y,a) ∈ {z : Coord | z.1 < k.H i z.2.1} from hh.2),
      (continuous_fst (Y := Plane × ℝ)).continuousAt.eventually (Ioi_mem_nhds hh.1),
      (continuous_snd.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds ha)]
      with z htop hlow hz
    have tmem : z.1 ∈ Ico k.b (k.H i z.2.1) := ⟨le_of_lt hlow,htop⟩
    have native := M.ambient z.2.1 i _ (Ico_subset_Icc_self tmem)
    rw [(c i).Pphys_eq (m i) hτ hT narrow _ _ native,
      (c i).Qphys_eq (m i) hτ hT narrow _ _ native]
    have eq := k.actual i z.2.1 z.1 tmem z.2.2 hz
    rw [M.pos,M.state] at eq
    rw [field_eq h i]
    · exact eq
    · rw [time_event,transverse_event]
      exact ⟨k.start.le.trans tmem.1,tmem.2⟩

theorem Matches.safe_pde (M : Matches b c m k.toSeparate) (h : k.Covered) (y : Plane) :
    ∀ᶠ z in (chart h).incoming y,
      Cuts.field h ((chart h).physicalPoint y z) ∈ b.K ∧
      equation A D (Cuts.field h) ((chart h).physicalPoint y z) := by
  let i := pick h y
  filter_upwards [(chart h).incoming_inside y] with z hz
  let p := (chart h).physicalPoint y z
  have ht : time 2 p ∈ Ioo 0 (k.H i (FullAtlas.transverse p)) := by
    simp only [p,Chart.physicalPoint,time_event,transverse_event]
    have hh := late h y z.1 hz.1
    exact ⟨k.start.trans hh.1,hh.2⟩
  have germ := field_germ h i p ht
  have mem : p ∈ Overlap.domain (k.H i) := Ioo_subset_Ico_self ht
  change Cuts.field h p ∈ b.K ∧ equation A D (Cuts.field h) p
  unfold equation
  rw [germ.eq_of_nhds,germ.fderiv_eq (𝕜 := ℝ)]
  exact ⟨(M.law i).safe mem,(M.law i).pde p mem ht.1⟩

/-- The rank-one limit and eigenpair are for the physical system, after
projecting out all auxiliary variables of the tilted construction. -/
theorem Matches.contact_rank (M : Matches b c m k.toSeparate) (sys : Symmetric A D B Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (h : k.Covered) (y : Plane) : (chart h).ContactRank A D y := by
  haveI : ((chart h).incoming y).NeBot := by unfold Chart.incoming; infer_instance
  have ev := M.safe_pde h y
  have safe := b.inside (b.compact.isClosed.mem_of_tendsto ((chart h).incoming_state y)
    (ev.mono fun _ e => e.1))
  exact (chart h).contact_rank (M.liftAlong hτ hT narrow h y)
    (ev.mono fun _ e => e.2) (sys.longitudinal _ safe).continuousAt
    (fun j => (sys.transverse j _ safe).continuousAt)

end
end Cusp.FullClock

#print axioms Cusp.FullAtlas.Chart.scaled_identity
#print axioms Cusp.FullAtlas.Chart.characteristic
#print axioms Cusp.FullClock.Matches.contact_rank
