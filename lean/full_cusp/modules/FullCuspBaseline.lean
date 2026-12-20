import FullCuspStrip
import Germ

/-!
# Removing the size of the change of time

The index of the flat cut is fixed. Its discrepancy from the plane
wave and the discrepancy of its lifespan from the plane prediction
are bounded by a multiple of ε. The other cuts only have uniform
derivative bounds, which need not be small.

We compare at the fixed label zero. The interval on which a tilted
cut can outlive the flat one is bounded by a multiple of ε. Any
ordered derivative in physical amplitude coordinates agrees on the
open overlap. Continuity and one more time derivative give the same
order of error for that derivative through the top of every cut.
-/
namespace Cusp.FullAtlas.Cuts
noncomputable section

open Set Filter Cusp.FullCover Cusp.FullLeaves Cusp.Chain
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g}

/-- The plane spacing at the critical label is λ' (Tf - Tstar). -/
structure PlaneControl (G : Geometry g) where
  base : ι
  Tf : ℝ
  Tstar : ℝ
  speed : ℝ
  ε : ℝ
  C : ℝ
  D : ℝ
  size : 0 ≤ ε
  coefficient : 0 ≤ C
  shift : 0 ≤ D
  flat : ∀ y, g.H base y = Tf
  prediction : |Tf-Tstar| ≤ D*ε
  spacing : ∀ y, |g.P base 1 Tf y 0 - speed*(Tf-Tstar)| ≤ C*ε

namespace PlaneControl

variable (h : PlaneControl G)

def width : ℝ := (h.C + |h.speed| * h.D)/G.a
def finish : ℝ := h.Tf + h.width*h.ε

theorem width_nonneg : 0 ≤ h.width :=
  div_nonneg (add_nonneg h.coefficient (mul_nonneg (abs_nonneg _) h.shift)) G.slow.le

theorem ordered : h.Tf ≤ h.finish :=
  le_add_of_nonneg_right (mul_nonneg h.width_nonneg h.size)

/-- A bound on a single graph value of the flat cut suffices. -/
theorem slack (y : Angles) : g.P h.base 1 h.Tf y 0 ≤ G.a*(h.finish-h.Tf) := by
  have cmp := mul_le_mul_of_nonneg_left h.prediction (abs_nonneg h.speed)
  have val := (le_abs_self _).trans (h.spacing y)
  have aux := le_abs_self (h.speed*(h.Tf-h.Tstar))
  rw [abs_mul] at aux
  rw [finish,add_sub_cancel_left,width,← mul_assoc,mul_div_cancel₀ _ G.slow.ne']
  linarith only [cmp,val,aux]

theorem upper (i : ι) (y : Angles) : g.H i y ≤ h.finish := by
  rcases le_total (g.H i y) h.Tf with early|late
  · exact early.trans h.ordered
  have t₀ : g.b ≤ h.Tf := ((g.high' h.base y).trans_eq (h.flat y)).le
  have live : h.Tf ∈ Icc g.b (g.H i y) := ⟨t₀,late⟩
  have gap : G.a*(g.H i y - h.Tf) ≤ g.P i 1 h.Tf y 0 - g.P i 1 (g.H i y) y 0 :=
    ((G.strip i).increment live ((G.strip i).top_mem y) late (G.strip i).zero_mem).1
  have interior : (0:ℝ) ∈ Icc (-g.R) g.R := ⟨neg_nonpos.mpr g.rad.le,g.rad.le⟩
  rw [g.P_eq i h.base y 1 (by decide) h.Tf live ⟨t₀,(h.flat _).ge⟩ 0 interior] at gap
  apply le_of_mul_le_mul_left _ G.slow
  linarith only [gap,h.slack y,g.nonnegative i y 0 interior]

theorem first (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Icc (-g.R) g.R)
    (zero : g.P i 1 (g.H i y) y x = 0) : h.Tf ≤ g.H i y := by
  by_contra! early
  have inner : g.H i y ∈ Ico g.b (g.H h.base y) :=
    ⟨(g.high' i y).le,early.trans_eq (h.flat y).symm⟩
  rw [g.P_eq i h.base y 1 (by decide) _ ⟨inner.1,le_rfl⟩ (Ico_subset_Icc_self inner) x hx] at zero
  exact (g.positive h.base y _ inner x hx).ne zero.symm

theorem time_error (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Icc (-g.R) g.R)
    (zero : g.P i 1 (g.H i y) y x = 0) :
    |g.H i y - h.Tstar| ≤ (h.D+h.width)*h.ε := by
  have upper := h.upper i y
  unfold finish at upper
  obtain ⟨lower,high⟩ := abs_le.mp h.prediction
  apply abs_le.mpr
  constructor
  · linarith only [lower,h.first i y hx zero,mul_nonneg h.width_nonneg h.size]
  · linarith only [upper,high]

/-- To use a fixed curvature κ, it suffices to make a scalar multiple
of ε smaller than the prescribed tilt gain. -/
theorem narrow {κ : ℝ} (small : h.width*h.ε < h.Tf*κ/20) :
    h.finish < h.Tf*(1+κ/20) := by
  unfold finish
  linarith only [small]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Once the upper time is known, the transfer is a one-dimensional
argument along a fixed label and transverse position. The errors e
can take values in any normed space. -/
theorem transfer {K M : ℝ} (hM : 0 ≤ M) (y : Angles)
    (e : ι → ℝ → F)
    (cont : ∀ i, ContinuousOn (e i) (Icc g.b (g.H i y)))
    (overlap : ∀ i, ∀ t, g.b < t → t < g.H i y → t < h.Tf → e i t = e h.base t)
    (flat : ∀ t ∈ Icc g.b h.Tf, ‖e h.base t‖ ≤ K*h.ε)
    (rate : ∀ i, ∀ t ∈ Ioo g.b (g.H i y), DifferentiableAt ℝ (e i) t ∧ ‖deriv (e i) t‖ ≤ M)
    (i : ι) {t : ℝ} (ht : t ∈ Icc g.b (g.H i y)) :
    ‖e i t‖ ≤ (K+M*h.width)*h.ε := by
  let T := min (g.H i y) h.Tf
  have base : g.b < h.Tf := (g.high' h.base y).trans_eq (h.flat y)
  have live : g.b < T := lt_min (g.high' i y) base
  have eq (u : ℝ) (hu : u ∈ Icc g.b T) : e i u = e h.base u := by
    have closure : u ∈ closure (Ioo g.b T) := by rw [closure_Ioo live.ne]; exact hu
    haveI : (𝓝[Ioo g.b T] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp closure
    have left : ContinuousOn (e i) (Icc g.b T) :=
      (cont i).mono (Icc_subset_Icc_right (min_le_left _ _))
    have right : ContinuousOn (e h.base) (Icc g.b T) :=
      (cont _).mono (Icc_subset_Icc_right ((min_le_right _ _).trans_eq (h.flat y).symm))
    have a : Tendsto (e i) (𝓝[Ioo g.b T] u) (𝓝 (e i u)) := (left u hu).mono Ioo_subset_Icc_self
    have b : Tendsto (e h.base) (𝓝[Ioo g.b T] u) (𝓝 (e h.base u)) :=
      (right u hu).mono Ioo_subset_Icc_self
    refine tendsto_nhds_unique a (b.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨lw,rw⟩ := lt_min_iff.mp hw.2
    exact (overlap i w hw.1 lw rw).symm
  rcases le_total t h.Tf with done|late
  · rw [eq _ ⟨ht.1,le_min ht.2 done⟩]
    rw [add_mul]
    exact (flat _ ⟨ht.1,done⟩).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hM h.width_nonneg) h.size))
  have seg : Icc h.Tf (g.H i y) ⊆ Icc g.b (g.H i y) := Icc_subset_Icc_left base.le
  have interior : Ico h.Tf (g.H i y) ⊆ Ioo g.b (g.H i y) :=
    fun _ hu => ⟨base.trans_le hu.1,hu.2⟩
  have bound := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f' := deriv (e i)) ((cont i).mono seg)
    (fun u hu => (rate i u (interior hu)).1.hasDerivAt.hasDerivWithinAt)
    (fun u hu => (rate i u (interior hu)).2) t ⟨late,ht.2⟩
  have now := norm_add_le (e i t - e i h.Tf) (e i h.Tf)
  rw [sub_add_cancel] at now
  have flat' : ‖e i h.Tf‖ ≤ K*h.ε := by
    rw [eq _ ⟨base.le,le_min (late.trans ht.2) le_rfl⟩]
    exact flat _ ⟨base.le,le_rfl⟩
  have stop := ht.2.trans (h.upper i y)
  unfold finish at stop
  linarith only [bound,now,flat',mul_le_mul_of_nonneg_left stop hM]

abbrev Coordinates := ℝ × Angles × ℝ

/-- The overlap equality of the undifferentiated graphs propagates to
any ordered word of ambient derivatives. Take the derivatives before
restricting to a variable top. -/
theorem mixed_transfer {I : Type*} {K M : ℝ} (hM : 0 ≤ M) (y : Angles)
    {x : ℝ} (hx : x ∈ Ioo (-g.R) g.R)
    (P : ι → Coordinates → F) (e : I → Coordinates) (α : List I)
    (agree : ∀ i y t, t ∈ Icc g.b (g.H i y) → t ∈ Icc g.b (g.H h.base y) →
      ∀ x ∈ Icc (-g.R) g.R, P i (t,y,x) = P h.base (t,y,x))
    (cont : ∀ i, ContinuousOn (fun t => mixed e α (P i) (t,y,x)) (Icc g.b (g.H i y)))
    (flat : ∀ t ∈ Icc g.b h.Tf, ‖mixed e α (P h.base) (t,y,x)‖ ≤ K*h.ε)
    (rate : ∀ i, ∀ t ∈ Ioo g.b (g.H i y),
      DifferentiableAt ℝ (fun u => mixed e α (P i) (u,y,x)) t ∧
      ‖deriv (fun u => mixed e α (P i) (u,y,x)) t‖ ≤ M)
    (i : ι) {t : ℝ} (ht : t ∈ Icc g.b (g.H i y)) :
    ‖mixed e α (P i) (t,y,x)‖ ≤ (K+M*h.width)*h.ε := by
  refine h.transfer hM y (fun j u => mixed e α (P j) (u,y,x)) cont ?_ flat rate i ht
  intro j u hb hu hu'
  have top : Continuous (fun z : Coordinates => g.H j z.2.1) :=
    (g.cH j).comp continuous_snd.fst
  have germ : P j =ᶠ[𝓝 (u,y,x)] P h.base := by
    have hm := isOpen_lt (continuous_fst (X := ℝ) (Y := Angles × ℝ)) top
    have hf : Continuous (fun z : Coordinates => z.1) := continuous_fst
    have hx' : Continuous (fun z : Coordinates => z.2.2) := continuous_snd.snd
    filter_upwards [hm.mem_nhds hu,
      (hf.tendsto (u,y,x)).eventually (Ioo_mem_nhds hb hu'),
      (hx'.tendsto (u,y,x)).eventually (isOpen_Ioo.mem_nhds hx)] with z hov hz hxz
    exact agree j _ _ ⟨hz.1.le,hov.le⟩ ⟨hz.1.le,(hz.2.trans_eq (h.flat _).symm).le⟩ _
      (Ioo_subset_Icc_self hxz)
  exact (Germ.mixed_eventuallyEq e α germ).eq_of_nhds

variable {I : Type*}

/-- One extra derivative is enough. The time entry in this estimate
is the ambient time direction, with both label and angle fixed. -/
structure WordBounds (h : PlaneControl G) (P : ι → Coordinates → F)
    (e : I → Coordinates) (α : List I) (K M : ℝ) : Prop where
  nonnegative : 0 ≤ M
  continuous : ∀ i y, ∀ x ∈ Ioo (-g.R) g.R,
    ContinuousOn (fun t => mixed e α (P i) (t,y,x)) (Icc g.b (g.H i y))
  base : ∀ y, ∀ x ∈ Ioo (-g.R) g.R, ∀ t ∈ Icc g.b h.Tf,
    ‖mixed e α (P h.base) (t,y,x)‖ ≤ K*h.ε
  derivative : ∀ i y, ∀ x ∈ Ioo (-g.R) g.R, ∀ t ∈ Ioo g.b (g.H i y),
    DifferentiableAt ℝ (mixed e α (P i)) (t,y,x) ∧
      ‖fderiv ℝ (mixed e α (P i)) (t,y,x) (1,0)‖ ≤ M

variable {K M : ℝ} {e : I → Coordinates} {α : List I}

theorem WordBounds.transfer {h : PlaneControl G} {P : ι → Coordinates → F}
    (w : WordBounds h P e α K M)
    (agree : ∀ i y t, t ∈ Icc g.b (g.H i y) → t ∈ Icc g.b (g.H h.base y) →
      ∀ x ∈ Icc (-g.R) g.R, P i (t,y,x) = P h.base (t,y,x))
    (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Ioo (-g.R) g.R)
    {t : ℝ} (ht : t ∈ Icc g.b (g.H i y)) :
    ‖mixed e α (P i) (t,y,x)‖ ≤ (K+M*h.width)*h.ε := by
  refine h.mixed_transfer w.nonnegative y hx P e α agree
    (fun j => w.continuous j y x hx) (w.base y x hx) ?_ i ht
  intro j u hu
  obtain ⟨diff,bound⟩ := w.derivative j y x hx u hu
  have line : HasDerivAt (fun s : ℝ => (s,y,x)) (1,0) u :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have comp := diff.hasFDerivAt.comp_hasDerivAt u line
  refine ⟨comp.differentiableAt,?_⟩
  exact comp.deriv.symm ▸ bound

def positionError (g : Cuts ι 2 E) (k : ℕ) (ref : Coordinates → ℝ)
    (i : ι) (z : Coordinates) := g.P i k z.1 z.2.1 z.2.2 - ref z

def stateError (g : Cuts ι 2 E) (k : ℕ) (ref : Coordinates → E)
    (i : ι) (z : Coordinates) := g.Q i k z.1 z.2.1 z.2.2 - ref z

/-- Use index zero for the position and one for the spacing. -/
theorem position {k : ℕ} (hk : k ≤ 4) {ref : Coordinates → ℝ}
    (w : WordBounds h (positionError g k ref) e α K M)
    (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Ioo (-g.R) g.R)
    {t : ℝ} (ht : t ∈ Icc g.b (g.H i y)) :
    ‖mixed e α (positionError g k ref i) (t,y,x)‖ ≤ (K+M*h.width)*h.ε := by
  refine w.transfer ?_ i y hx ht
  intro j z u hj hb a ha
  exact congrArg (fun r => r - ref (u,z,a)) (g.P_eq j h.base z k hk u hj hb a ha)

theorem state {k : ℕ} (hk : k ≤ 2) {ref : Coordinates → E}
    (w : WordBounds h (stateError g k ref) e α K M)
    (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Ioo (-g.R) g.R)
    {t : ℝ} (ht : t ∈ Icc g.b (g.H i y)) :
    ‖mixed e α (stateError g k ref i) (t,y,x)‖ ≤ (K+M*h.width)*h.ε := by
  refine w.transfer ?_ i y hx ht
  intro j z u hj hb a ha
  exact congrArg (fun r => r - ref (u,z,a)) (g.Q_eq j h.base z k hk u hj hb a ha)

end PlaneControl
end
end Cusp.FullAtlas.Cuts
#print axioms Cusp.FullAtlas.Cuts.PlaneControl.mixed_transfer
#print axioms Cusp.FullAtlas.Cuts.PlaneControl.time_error
#print axioms Cusp.FullAtlas.Cuts.PlaneControl.position
#print axioms Cusp.FullAtlas.Cuts.PlaneControl.state
