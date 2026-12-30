import MHDFourCusp.TiltedCollarRoots
import MHDFourCusp.TiltedWindowInverse

/-!
# One smooth chart along the whole closed side ray

Choose roots in one fixed open physical interval, using a default value
where no root exists. At each point of the closed ray, compactness of
the *physical* interval propagates the two strict signs and monotonicity
to a full neighborhood. Thus each choice agrees with the ordinary local
inverse, even at the two time endpoints.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart D db label forward pressureX jetAt)
open PressureRows.Chart (restartRayAt windowPressure chosen_window_inverse)
open GraphVector.FixedWall (normal value value_deriv)
open scoped ContDiff
open Classical

variable {q : Chart} {y : Strip.Point 2} {N : ℕ} {A ε t₀ t C : ℝ}

def offset (q : Chart) (y : Strip.Point 2) (t₀ : ℝ) : ℝ := sliceLevel q y t₀-y 0

def Inside (q : Chart) (y : Strip.Point 2) (t₀ ε : ℝ) (z : Point) (x : ℝ) : Prop :=
  x ∈ Ioo (center q y t₀-ε^18) (center q y t₀+ε^18) ∧
  windowPressure q.u q.e z x = label z + offset q y t₀

def collarChart (q : Chart) (y : Strip.Point 2) (t₀ ε : ℝ) : Chart :=
  ⟨q.u,fun z => if h : ∃ x, Inside q y t₀ ε z x then h.choose else 0,q.e⟩

theorem offset_eq (q : Chart) (y : Strip.Point 2) (t₀ t : ℝ) :
    label (atLabel t y)+offset q y t₀ = sliceLevel q y t₀ := by
  rw [label_at,offset,add_sub_cancel]

theorem Window.nearby (w : Window q y t₀ t ε C) (h : Cylinder q y N A ε t₀)
    (ht : t ∈ spanTime t₀ ε) :
    ∀ᶠ z in 𝓝 (atLabel t y), Inside q y t₀ ε z ((collarChart q y t₀ ε).Φ z) ∧
      StrictMonoOn (windowPressure q.u q.e z)
        (Ioo (center q y t₀-ε^18) (center q y t₀+ε^18)) := by
  let X := center q y t₀
  let L := X-ε^18
  let R := X+ε^18
  let p := atLabel t y
  let good := fun (z : Point) (x : ℝ) => DifferentiableAt ℝ q.u (restartRayAt z x) ∧
    0 < normal q.u q.e.ℓ z x
  have hLR : L ≤ R := by dsimp [L,R]; linarith only [show 0 ≤ ε^18 by positivity]
  have ray : Continuous (fun z : Point × ℝ => restartRayAt z.1 z.2) := by
    unfold restartRayAt
    fun_prop
  have tube : ∀ᶠ z in 𝓝 p, ∀ x ∈ Icc L R, good z x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have smooth := (h t ht x hx).1
    have pos : 0 < q.e.ℓ (D db q.u (phys y t x)) :=
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (w.slope x hx)
    have cont : ContinuousAt (fun v => q.e.ℓ (D db q.u v)) (phys y t x) :=
      q.e.ℓ.continuous.continuousAt.comp (step_smooth smooth (some 0)).continuousAt
    have near : ∀ᶠ v in 𝓝 (phys y t x),
        DifferentiableAt ℝ q.u v ∧ 0 < q.e.ℓ (D db q.u v) := by
      filter_upwards [(smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
        cont.eventually (lt_mem_nhds pos)] with v hv hp
      exact ⟨hv.differentiableAt le_rfl,hp⟩
    exact (ray.continuousAt (x := (p,x))).tendsto.eventually near
  have cont (x : ℝ) (hx : x ∈ Icc L R) :
      ContinuousAt (fun z => windowPressure q.u q.e z x) p := by
    have hr : Continuous (fun z => restartRayAt z x) :=
      ray.comp (continuous_id.prodMk continuous_const)
    exact q.e.ℓ.continuous.continuousAt.comp
      ((h t ht x hx).1.continuousAt.comp (f := fun z => restartRayAt z x) hr.continuousAt)
  have lev : ContinuousAt (fun z => label z+offset q y t₀) p :=
    label.continuous.continuousAt.add continuousAt_const
  have low : windowPressure q.u q.e p L < label p + offset q y t₀ := by
    rw [offset_eq]; exact w.left
  have high : label p + offset q y t₀ < windowPressure q.u q.e p R := by
    rw [offset_eq]; exact w.right
  filter_upwards [tube,(cont L (left_mem_Icc.mpr hLR)).eventually_lt lev low,
    lev.eventually_lt (cont R (right_mem_Icc.mpr hLR)) high] with z hz hl hr
  have diff (x : ℝ) (hx : x ∈ Icc L R) :
      HasDerivAt (windowPressure q.u q.e z) (normal q.u q.e.ℓ z x) x :=
    value_deriv (hz x hx).1
  have positive := fun x hx => (hz x hx).2
  obtain ⟨x,hx,he,_⟩ := FromGraph.branch_root hLR diff positive hl hr
  have hex : ∃ x, Inside q y t₀ ε z x := ⟨x,hx,he⟩
  refine ⟨?_,(FromGraph.branch_strict diff positive).mono Ioo_subset_Icc_self⟩
  simp only [collarChart,dif_pos hex]
  exact hex.choose_spec

structure Inverted (q : Chart) (y : Strip.Point 2) (t₀ t ε : ℝ) : Prop where
  inside : (collarChart q y t₀ ε).Φ (atLabel t y) ∈
    Ioo (center q y t₀-ε^18) (center q y t₀+ε^18)
  level : q.e.ℓ ((collarChart q y t₀ ε).U (atLabel t y)) = sliceLevel q y t₀
  graph : ContDiffAt ℝ ∞ (collarChart q y t₀ ε).Φ (atLabel t y)
  inverse : (collarChart q y t₀ ε).InverseAt (offset q y t₀)
    ((collarChart q y t₀ ε).graph (atLabel t y))
  anchor : forward q.u q.e.ℓ (offset q y t₀)
    ((collarChart q y t₀ ε).graph (atLabel t y)) = atLabel t y

theorem Window.inverse (w : Window q y t₀ t ε C) (h : Cylinder q y N A ε t₀)
    (ht : t ∈ spanTime t₀ ε) : Inverted q y t₀ t ε := by
  let z := atLabel t y
  let c := collarChart q y t₀ ε
  have near := w.nearby h ht
  obtain ⟨⟨hx,hv⟩,_⟩ := near.self_of_nhds
  have hx' := Ioo_subset_Icc_self hx
  have hpos : 0 < deriv (windowPressure q.u q.e z) (c.Φ z) := by
    change 0 < deriv (value q.u q.e.ℓ (atLabel t y)) _
    rw [(h.pressure_diff ht _ hx').deriv]
    exact lt_of_lt_of_le (by norm_num) (w.slope _ hx')
  have inv := chosen_window_inverse (u := q.u) (e := q.e) (φ := c.Φ)
    (L := fun _ => center q y t₀-ε^18) (R := fun _ => center q y t₀+ε^18)
    (c := offset q y t₀) (z := z) continuousAt_const continuousAt_const
    (near.mono fun _ hz => hz.1) (near.mono fun _ hz => hz.2)
    (h t ht _ hx').1 hpos
  refine ⟨hx,hv.trans (offset_eq _ _ _ _),inv.1,inv.2,?_⟩
  change q.e.ℓ (q.u (c.graph z)) = label z + offset q y t₀ at hv
  change forward q.u q.e.ℓ (offset q y t₀) (c.graph z) = z
  rw [forward,hv,add_sub_cancel_right,Chart.graph_label,Chart.graph,add_assoc,← add_smul,
    sub_add_sub_cancel,sub_self,zero_smul,add_zero]

theorem Window.start (w : Window q y t₀ t₀ ε C) (h : Cylinder q y N A ε t₀) :
    (collarChart q y t₀ ε).Φ (atLabel t₀ y) = q.Φ (atLabel t₀ y) := by
  have init := w.inverse h (start_mem _ _)
  have mono := FromGraph.branch_strict (h.pressure_diff (start_mem _ _))
    (fun x hx => lt_of_lt_of_le (by norm_num) (w.slope x hx))
  exact mono.injOn (Ioo_subset_Icc_self init.inside) (center_mem _ _) init.level

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Window.inverse
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Window.start
