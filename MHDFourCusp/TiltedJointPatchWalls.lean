import MHDFourCusp.TiltedJointPatchEntry

/-!
# Restart walls from a larger old pressure slice

Follow the two outside labels back to the old cut. This gives globally
periodic walls which are continuous at every point tested, including the
seams. On the joining face the old gauge and positive spacing prove all
the bracket tests by one-dimensional inversion. Only positive restarted
times require physical estimates and local inverse charts.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureRows (Axis label db)
open MHD.PressureRows.Chart (atLong atLong_label)
open MHD.PressureEnergy (Box Space event)
open MHD.Divergence (dt)
open scoped ContDiff

variable {q : PressureRows.Chart} {D : Set Point} {U : Point → State} {c l r s t : ℝ}
    {x : Point} {L R f : Point → ℝ} {B b : Box} {g : Point → ℝ}

/-- At a single point on the old face, a wider chart provides the
closed physical bracket, the strict walls, and the unique interior root. -/
theorem Bracket.incoming (hl : ContinuousAt L x) (hr : ContinuousAt R x)
    (hL : L x = f (atLong x l)) (hR : R x = f (atLong x r))
    (gap : label x ∈ Ioo l r)
    (old : ∀ a ∈ Icc l r, Represents D U (position q f) c (atLong x a)) :
    Bracket D U q c L R x ∧ f x ∈ Ioo (L x) (R x) := by
  let F := fun a => f (atLong x a)
  have order := gap.1.trans gap.2
  have line (a : ℝ) : HasDerivAt (atLong x) db a := by
    simpa only [one_smul,atLong] using
      (((hasDerivAt_id' a).sub_const (label x)).smul_const db).const_add x
  have derivF (a) (ha : a ∈ Icc l r) :
      HasDerivAt F ((position q f).J (atLong x a)) a :=
    ((old a ha).smooth.graph.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a (line a)
  have cont : ContinuousOn F (Icc l r) :=
    fun a ha => (derivF a ha).continuousAt.continuousWithinAt
  have inc : StrictMonoOn F (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont ?_
    intro a ha
    rw [interior_Icc] at ha
    have h := Ioo_subset_Icc_self ha
    rw [(derivF a h).deriv]
    exact (old a h).smooth.valid.positive
  have eq (a : ℝ) : (position q f).graph (atLong x a) = atLong x (F a) := by
    rw [PressureRows.Chart.graph,atLong_label]
    change x + (a-label x) • db + (F a-a) • db = x + (F a-label x) • db
    rw [add_assoc,← add_smul,add_comm (a-label x),sub_add_sub_cancel]
  have level (a) (ha : a ∈ Icc l r) : q.e.ℓ (U (atLong x (F a))) = a+c := by
    rw [← eq,← (old a ha).field.self_of_nhds]
    have e := (old a ha).gauge.self_of_nhds
    rwa [atLong_label] at e
  have base : F (label x) = f x := by simp [F,atLong]
  have hl' := left_mem_Icc.mpr order.le
  have hr' := right_mem_Icc.mpr order.le
  have hx := Ioo_subset_Icc_self gap
  have room : f x ∈ Ioo (L x) (R x) := by
    rw [hL,hR]
    exact ⟨(inc hl' hx gap.1).trans_eq base,base.symm.trans_lt (inc hx hr' gap.2)⟩
  have cover (a) (ha : a ∈ Icc (L x) (R x)) : ∃ y ∈ Icc l r, F y = a := by
    rw [hL,hR] at ha
    exact intermediate_value_Icc order.le cont ha
  refine ⟨⟨hl,hr,?_,?_,?_,?_⟩,room⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := cover a ha
    rw [← eq]
    have h := old y hy
    exact ⟨h.inside,h.field,h.smooth.physical.continuousAt.congr h.field⟩
  · rw [hL]
    exact (level l hl').trans_lt (add_lt_add_right gap.1 _)
  · rw [hR]
    exact (add_lt_add_right gap.2 _).trans_eq (level r hr').symm
  · refine ⟨f x,⟨room,by simpa only [base] using level (label x) hx⟩,?_⟩
    rintro a ⟨ha,he⟩
    obtain ⟨y,hy,rfl⟩ := cover a (Ioo_subset_Icc_self ha)
    have e : y = label x := add_right_cancel ((level y hy).symm.trans he)
    exact (congrArg F e).trans base

/-- Reset physical time, retaining the pressure and transverse labels. -/
def back (B : Box) (g : Point → ℝ) (s : ℝ) (x : Point) : Point :=
  x + (B.start + s*g x - Cartesian.time 2 x) • dt

theorem back_section (hg : Lapse B g) (s u : ℝ) (z : Space) :
    back B g s (sectionPoint B g u z) = sectionPoint B g s z := by
  have time (a : ℝ) : Cartesian.time 2 (event a z) = a := by
    simp [event,PressureEnergy.vec,Cartesian.time,Cartesian.e]
  unfold back sectionPoint
  rw [time,hg.fixed (B.start+u*g (event 0 z)) z]
  set a := B.start+u*g (event 0 z)
  set d := B.start+s*g (event 0 z)
  change a • dt + Cartesian.spatial 2 z + (d-a) • dt = d • dt + Cartesian.spatial 2 z
  rw [sub_smul]
  abel

def oldWall (B : Box) (g f : Point → ℝ) (s a : ℝ) (x : Point) :=
  f (atLong (back B g s x) a)

theorem oldWall_periodic (hg : Lapse B g) (hf : ∀ j, Function.Periodic f (B.shift j))
    (s a : ℝ) (j : Axis) : Function.Periodic (oldWall B g f s a) (B.shift j) := by
  intro x
  have hb : back B g s (x+B.shift j) = back B g s x+B.shift j := by
    simp only [back,time_shift_pressure,hg.periodic j x]
    abel
  have hl (p : Point) : label (p+B.shift j) = label p := by
    rw [map_add,Box.shift,map_smul]
    have h : label (PressureEnergy.vec (.y j)) = 0 := PressureRows.label_y j
    rw [h,smul_zero,add_zero]
  have ha : atLong (back B g s (x+B.shift j)) a = atLong (back B g s x) a+B.shift j := by
    simp only [hb,atLong,hl]
    abel
  exact (congrArg f ha).trans (hf j _)

theorem oldWall_cont (hg : Lapse B g) {a : ℝ} {z : Space}
    (hc : ContinuousAt f (atLong (sectionPoint B g s z) a)) (u : ℝ) :
    ContinuousAt (oldWall B g f s a) (sectionPoint B g u z) := by
  have hb : Continuous (back B g s) :=
    continuous_id.add (((continuous_const.add (continuous_const.mul hg.cont)).sub
      (Cartesian.time 2).continuous).smul continuous_const)
  have ha : Continuous (fun x => atLong (back B g s x) a) :=
    hb.add ((continuous_const.sub (label.continuous.comp hb)).smul continuous_const)
  refine ContinuousAt.comp (g := f) (f := fun x => atLong (back B g s x) a) ?_ ha.continuousAt
  dsimp only
  rwa [back_section hg]

theorem gap_of_wider (hl : l < b.lo 0) (hr : b.hi 0 < r) (z : Top.Cell b) :
    label (sectionPoint B g s z) ∈ Ioo l r := by
  have he : label (sectionPoint B g s z) = z.val 0 := LowerMatrix.label _ _
  rw [he]
  exact ⟨hl.trans_le (z.property.1 0),(z.property.2 0).trans_lt hr⟩

/-- The old cut is tested on the *larger* label interval. The new
physical data are only required for positive time increments. -/
theorem patch_of_buffer {sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi} {hg : Lapse B g}
    (hs : 0 ≤ s) (hst : s ≤ t) (old : (atlas q D U c sub hg).Runs f s)
    (per : ∀ j, Function.Periodic q.u (B.shift j))
    (gap : ∀ z : Top.Cell b, label (sectionPoint B g s z) ∈ Ioo l r)
    (wide : ∀ z : Top.Cell b, ∀ a ∈ Icc l r,
      Represents D U (position q f) c (atLong (sectionPoint B g s z) a))
    (fresh : ∀ u ∈ Ioc s t, ∀ z : Top.Cell b,
      let x := sectionPoint B g u z
      let A := f (atLong (sectionPoint B g s z) l)
      let C := f (atLong (sectionPoint B g s z) r)
      (∀ a ∈ Icc A C, atLong x a ∈ D ∧ q.u =ᶠ[𝓝 (atLong x a)] U ∧
        ContinuousAt U (atLong x a)) ∧
      q.e.ℓ (U (atLong x A)) < label x+c ∧ label x+c < q.e.ℓ (U (atLong x C)) ∧
      (∃! a, a ∈ Ioo A C ∧ q.e.ℓ (U (atLong x a)) = label x+c) ∧
      ∀ a ∈ Ioo A C, q.e.ℓ (U (atLong x a)) = label x+c →
        ∃ φ, Smooth (PressureRows.Chart.mk U φ q.e) x ∧ (PressureRows.Chart.mk U φ q.e).graph x = atLong x a) :
    (atlas q D U c sub hg).Patch f s t := by
  let L := oldWall B g f s l
  let R := oldWall B g f s r
  have bounds (z : Top.Cell b) := (gap z).1.trans (gap z).2
  have left (u : ℝ) (z : Top.Cell b) : ContinuousAt L (sectionPoint B g u z) :=
    oldWall_cont hg (wide z l (left_mem_Icc.mpr (bounds z).le)).smooth.graph.continuousAt u
  have right (u : ℝ) (z : Top.Cell b) : ContinuousAt R (sectionPoint B g u z) :=
    oldWall_cont hg (wide z r (right_mem_Icc.mpr (bounds z).le)).smooth.graph.continuousAt u
  have eqL (u : ℝ) (z : Top.Cell b) :
      L (sectionPoint B g u z) = f (atLong (sectionPoint B g s z) l) := by
    rw [show L = oldWall B g f s l from rfl,oldWall,back_section hg]
  have eqR (u : ℝ) (z : Top.Cell b) :
      R (sectionPoint B g u z) = f (atLong (sectionPoint B g s z) r) := by
    rw [show R = oldWall B g f s r from rfl,oldWall,back_section hg]
  have start (z : Top.Cell b) := Bracket.incoming (left s z) (right s z) (eqL s z)
    (eqR s z) (gap z) (wide z)
  refine patch_of_pressure (L := L) (R := R) hs hst old per
    (oldWall_periodic hg old.periodic s l) (oldWall_periodic hg old.periodic s r) ?_
    (fun z => (start z).2) ?_
  · intro u hu z
    rcases hu.1.eq_or_lt with h|h
    · subst u
      exact (start z).1
    obtain ⟨live,lower,upper,roots,_⟩ := fresh u ⟨h,hu.2⟩ z
    refine ⟨left u z,right u z,?_,?_,?_,?_⟩
    · rwa [eqL,eqR]
    · rwa [eqL]
    · rwa [eqR]
    · rwa [eqL,eqR]
  · intro u hu z
    dsimp only
    rw [eqL,eqR]
    exact (fresh u hu z).2.2.2.2

end MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.Tilted.Bracket.incoming
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.Tilted.patch_of_buffer
