import FullCuspLift

/-!
# The physical chart on each individual cut

The identities for the limiting mixed graph are first obtained in the
native period cell. Periodicity of the field gives the identities in
physical coordinates, including labels whose representatives lie on a
face of the cell.
-/
namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)
  (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)

theorem positive (y : Plane) (t : ℝ)
    (ht : t/(1+i.d y) ∈ Ioo (Plane.T w x₀-τ) c.S) (a : ℝ) :
    0 < c.P m 1 t y a := by
  have h := (m.spacing (Ioo_subset_Icc_self ht) (cell g.ref.width per_pos y a)).2.2
  unfold P entry
  rw [c.coord_eq _ _ _ (Ioo_subset_Icc_self ht)]
  exact (m.positive_spacing (Ioo_subset_Ico_self ht) (cell g.ref.width per_pos y a)).trans_eq h.symm

theorem amplitude (y : Plane) (t : ℝ)
    (ht : t/(1+i.d y) ∈ Icc (Plane.T w x₀-τ) c.S)
    (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    ℓ (c.Q m 0 t y a - f x₀) = a := by
  have h := (m.spacing ht (cell g.ref.width per_pos y a)).2.1
  rw [g.label,ContinuousLinearMap.comp_apply,map_sub] at h
  unfold Q entry
  rw [c.coord_eq _ _ _ ht]
  exact h.trans (cell_label g.ref.width per_pos y a ha)

include c in
theorem velocity (y : Plane) (x t : ℝ) :
    toTilt i.d (FullAtlas.event t x y) = FullAtlas.event (t/(1+i.d y)) x y := by
  let z := FullAtlas.event t x y
  have l : lapse i.d z = 1+i.d y := by
    change 1 + i.d (FullAtlas.transverse z) = _
    rw [FullAtlas.transverse_event]
  have eq : FullAtlas.transverse (toTilt i.d z) = y :=
    (transverse_tilt _ _).trans (FullAtlas.transverse_event t x y)
  rw [← FullAtlas.event_coordinates (toTilt i.d (FullAtlas.event t x y)),
    time_tilt (c.physical.forward z).ne',l,longitudinal_tilt,eq,
    FullAtlas.time_event,FullAtlas.long_event]

set_option maxHeartbeats 800000 in
theorem actual (y : Plane) (t : ℝ)
    (ht : t/(1+i.d y) ∈ Ioo (Plane.T w x₀-τ) c.S) (a : ℝ) :
    c.U (FullAtlas.event t (c.P m 0 t y a) y) = c.Q m 0 t y a := by
  obtain ⟨C,_,app⟩ := c.graph.attach m
  have h := (app _ ht (cell g.ref.width per_pos y a)).2.1
  rw [periodic_lift g.ref.width per_pos c.F c.source.periodic] at h
  unfold U u
  rw [Function.comp_apply,c.velocity y _ t,Function.comp_apply]
  unfold P Q entry
  rw [c.coord_eq _ _ _ (Ioo_subset_Icc_self ht)]
  exact congrArg FullShear.Aug.physical h.symm

theorem regular (y : Plane) (t : ℝ)
    (ht : t ∈ Ioo 0 (c.H y)) (x : ℝ) :
    DifferentiableAt ℝ c.U (FullAtlas.event t x y) := by
  have he : time 2 (FullAtlas.event t x y) ∈ Ioo 0 (c.H (FullAtlas.transverse (FullAtlas.event t x y))) :=
    by rw [FullAtlas.time_event,FullAtlas.transverse_event]; exact ht
  have dom : FullAtlas.event t x y ∈ FullAtlas.Overlap.domain c.H := Ioo_subset_Ico_self he
  have hs : ContDiffAt ℝ 1 c.U (FullAtlas.event t x y) :=
    c.asClassical.smooth.contDiffAt (FullAtlas.Overlap.domain_nhds c.top dom he.1)
  exact hs.differentiableAt le_rfl

theorem coord_continuous (small : δ ≤ 1/12) :
    Continuous (fun x : Coord => c.coord x.1 x.2.1 x.2.2) := by
  have h := continuous_fst.div (continuous_const.add
    (i.smooth.continuous.comp (continuous_fst.comp continuous_snd)))
    (fun x : Coord => (i.positive small x.2.1).ne')
  exact (continuous_const.max (h.min continuous_const)).prodMk continuous_snd


theorem entry_continuous (small : δ ≤ 1/12) (v : List (Cartesian.Index 2)) (hv : v.length ≤ 12) :
    Continuous (fun x : Coord => c.entry m v x.1 x.2.1 x.2.2) :=
  (liftJet_continuous m hv).comp_continuous (c.coord_continuous small)
    (fun x => c.coord_bounds x.1 x.2.1 x.2.2)

theorem pcontinuous (small : δ ≤ 1/12) (j : ℕ) (hj : j ≤ 4) :
    Continuous (fun x : Coord => c.P m j x.1 x.2.1 x.2.2) :=
  (c.entry_continuous m small (List.replicate j (some 0))
    (by rw [List.length_replicate]; omega)).snd

theorem qcontinuous (small : δ ≤ 1/12) (j : ℕ) (hj : j ≤ 2) :
    Continuous (fun x : Coord => c.Q m j x.1 x.2.1 x.2.2) :=
  FullShear.Aug.physical.continuous.comp ((c.entry_continuous m small (List.replicate j (some 0))
    (by rw [List.length_replicate]; omega)).fst.fst)

theorem pjet (j : ℕ) (hj : j < 4) (y : Plane) (t a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    HasDerivAt (c.P m j t y) (c.P m (j+1) t y a) a := by
  have hv : (List.replicate j (some 0 : Cartesian.Index 2)).length < 12 := by simp;omega
  have h := liftJet_label m hv (c.coord_bounds t y a) y ha
  unfold P
  rw [List.replicate_succ]
  exact h.snd

theorem qjet (j : ℕ) (hj : j < 2) (y : Plane) (t a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    HasDerivAt (c.Q m j t y) (c.Q m (j+1) t y a) a := by
  have hv : (List.replicate j (some 0 : Cartesian.Index 2)).length < 12 := by simp;omega
  have h := liftJet_label m hv (c.coord_bounds t y a) y ha
  unfold Q
  rw [List.replicate_succ]
  exact FullShear.Aug.physical.hasFDerivAt.comp_hasDerivAt a h.fst.fst


end Cut

/-- Physical time is uniformly comparable to native time on the entire
closed chart. Taking one more mixed derivative of the reference absorbs
all the limiting time differences, including the final one. -/
theorem FrameData.time_estimate (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ} {J : Init E} {i : Parameter δ} (c : Cut b J i)
      (m : c.graph.Graph), 160*Plane.T w x₀ *δ ≤ τ →
      ∀ j ≤ 4, ∀ y a, ∀ t ∈ Icc (baseTime w x₀ τ) (c.H y),
      ∀ s ∈ Icc (baseTime w x₀ τ) (c.H y),
      dist (c.P m j t y a) (c.P m j s y a) ≤ C * dist t s ∧
      dist (c.Q m j t y a) (c.Q m j s y a) ≤ C * dist t s := by
  obtain ⟨C,hC,h⟩ := b.plane_bound
  let L := (g.win.tol*(g.ref.c/100)+C)*2
  have pos := g.ref.positive
  have tol := g.win.positive
  have hL : 0 < L := by unfold L; positivity
  let π := FullShear.Aug.physical (E := E) (W := W)
  refine ⟨L+‖π‖*L,by positivity,?_⟩
  intro δ J i c m narrow j hj y a t ht s hs
  let v := List.replicate j (some 0 : Cartesian.Index 2)
  have hv : v.length ≤ 12 := by simp [v]; omega
  have ut := (c.frame_time hτ hT narrow y).2 _ ht
  have us := (c.frame_time hτ hT narrow y).2 _ hs
  have comp : |t/(1+i.d y) - s/(1+i.d y)| ≤ 2*dist t s := by
    have r := (Cut.initial_margin (i := i) hτ hT narrow y).1
    have hpos : 0 < 1+i.d y := by linarith
    rw [← sub_div,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,Real.dist_eq]
    linarith [mul_le_mul_of_nonneg_left r (abs_nonneg (t-s))]
  have bound : ‖c.entry m v t y a-c.entry m v s y a‖ ≤ L * dist t s := by
    unfold Cut.entry
    rw [c.coord_eq _ _ _ ut,c.coord_eq _ _ _ us]
    have lip := m.time_lipschitz hv us ut (cell g.ref.width per_pos y a) (B := C)
      (fun u hu => h (none::v) (by simp;omega) _ ⟨hu.1,hu.2.trans c.graph.htb⟩ _)
    unfold L
    rw [mul_assoc]
    exact lip.trans (mul_le_mul
      (add_le_add (mul_le_mul_of_nonneg_right c.graph.htol (by positivity)) (le_refl C))
      comp (abs_nonneg _) (by positivity))
  rw [dist_eq_norm,dist_eq_norm (c.Q m j t y a)]
  have pr : ‖c.P m j t y a-c.P m j s y a‖ ≤ L*dist t s :=
    (norm_snd_le _).trans bound
  have qr : ‖c.Q m j t y a-c.Q m j s y a‖ ≤ ‖π‖*L*dist t s := by
    unfold Cut.Q
    rw [← map_sub,mul_assoc]
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le _).trans ((norm_fst_le _).trans bound)) (norm_nonneg _))
  rw [add_mul]
  exact ⟨pr.trans (le_add_of_nonneg_right (by positivity)),
    qr.trans (le_add_of_nonneg_left (by positivity))⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Cut.actual
#print axioms Cusp.FullClock.Cut.qjet
#print axioms Cusp.FullClock.FrameData.time_estimate
