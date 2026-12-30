import MHDFourCusp.PhysicalEndpoint

/-!
# The exact physical endpoint for a variable datum

Work on one characteristic rectangle. The terminal state, weak
components and physical derivative all come from the same ray.
The limiting vector rules out even a local classical extension.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Interaction PlaneEquations Localization.Profile
open PlaneEndpoint (J V G A Singular)
open scoped ContDiff

variable {i : Family} {b E C δ r ε T a g : ℝ} {S : Set ℝ} {R : Set Point}
  {U : Field} {X : Scalar} {d : Localization.Profile} {z : State} {w : Family → ℝ}
  {J' X' v' G' A' : FirstContact.Scalar}

theorem actual_incoming
    (hp : PastEq T (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A')
    (hr : d.JetRegion S E δ r g ε T R J' X' v' G' A')
    (hc : d.Cusp δ r g ε T C J' X' v' G' a)
    (sol : ∀ q ∈ R, SolutionAt b U (graph X q))
    (ray : ∀ q ∈ R, CharacteristicAt i U X q)
    (hz : z ∈ oblique)
    (value : Tendsto (fun t => pulled U X (t,a)) (𝓝[<] T) (𝓝 z))
    (weak' : ∀ j, Tendsto (fun t => weak i U X j (t,a)) (𝓝[<] T) (𝓝 (w j)))
    (hg : Tendsto (fun t => G i U X t a) (𝓝[<] T) (𝓝 (genuine i z))) :
    G' T a = genuine i z ∧ PlaneRate.Incoming i U X b a T z (v' T a) w := by
  have hi := Ioo_mem_nhdsLT hr.base.start
  have ha := Ioo_subset_Icc_self hc.interior
  have hj : Tendsto (fun t => J' t a) (𝓝[<] T) (𝓝 (J' T a)) := by
    refine (hr.base.vertical ha _ (right_mem_Icc.mpr hr.base.start.le)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset hi Ioo_subset_Icc_self
  rw [hc.zero] at hj
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (hr.coef a hc.interior) hg ?_,
    hz,?_,value,hj.congr' ?_,(hr.wave a hc.interior).congr' ?_,weak',hc.nonzero⟩
  · filter_upwards [hi] with t ht
    rw [hp.genuine t ht.2]
  · filter_upwards [hi] with t ht
    have hq := hr.base.common (show (t,a) ∈ d.strip δ r ε T from ⟨Ioo_subset_Ico_self ht,ha⟩)
    refine ⟨ray _ hq,sol _ hq,?_⟩
    have hj' : 0 < J' t a := hr.base.positive _ hq
    rw [hp.spacing t ht.2] at hj'
    exact hj'
  · filter_upwards [hi] with t ht
    rw [hp.spacing t ht.2]
    rfl
  · filter_upwards [hi] with t ht
    rw [hp.wave t ht.2]
    rfl

theorem physical_singular
    (hp : PastEq T (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A')
    (hr : d.JetRegion S E δ r g ε T R J' X' v' G' A')
    (hc : d.Cusp δ r g ε T C J' X' v' G' a)
    (hi : PlaneRate.Incoming i U X b a T z (v' T a) w) :
    Singular U X a T (X' T a) := by
  have ht : Tendsto id (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have ha := Ioo_subset_Icc_self hc.interior
  have hx : Tendsto (fun s => X (s,a)) (𝓝[<] T) (𝓝 (X' T a)) := by
    have hy : ContinuousOn (fun s => X' s a) (Icc (d.time ε-δ) T) :=
      hr.base.closedX.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,ha⟩)
    have hT := hy T (right_mem_Icc.mpr hr.base.start.le)
    have hv := hT.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hr.base.start) Ioo_subset_Icc_self)
    refine hv.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr.base.start] with s hs
    rw [hp.position s hs.2]
    rfl
  have hq : Tendsto (fun t => graph X (t,a)) (𝓝[<] T) (𝓝 (T,X' T a)) :=
    ht.prodMk_nhds hx
  refine ⟨hq,?_⟩
  rintro ⟨F,hF,he⟩
  have hd : ContinuousAt (fun p => fderiv ℝ F p (0,1)) (T,X' T a) :=
    ((hF.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt
  have hl := (ht.const_sub T).smul (hd.tendsto.comp hq)
  rw [sub_self,zero_smul] at hl
  apply hi.coefficient_ne
  refine tendsto_nhds_unique_of_eventuallyEq hi.coefficient hl ?_
  filter_upwards [he] with t het
  simp only [Function.comp_apply,id_eq,het.fderiv_eq]

/-- The position and label are explicit outputs, so the same pair can
later be used for domain comparisons and ordering statements. -/
def PlaneCusp (d : Localization.Profile) (i : Family) (b E δ r g ε T C : ℝ)
    (S : Set ℝ) (R : Set Point) (U : Field) (X : Scalar) (a x : ℝ) : Prop :=
  ∃ (J' X' v' G' A' : FirstContact.Scalar) (z : State) (w : Family → ℝ),
    PastEq T (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A' ∧
    d.Tracks r T J' X' ∧ d.JetRegion S E δ r g ε T R J' X' v' G' A' ∧
    d.Cusp δ r g ε T C J' X' v' G' a ∧ X' T a = x ∧
    G' T a = genuine i z ∧ PlaneRate.Incoming i U X b a T z (v' T a) w ∧
    Tendsto (fun t => (T-t) • fderiv ℝ U (graph X (t,a)) (0,1)) (𝓝[<] T)
      (𝓝 ((-(genuine i z)⁻¹) • column i z)) ∧
    (-(genuine i z)⁻¹) • column i z ≠ 0 ∧ Singular U X a T x ∧
    StrictMonoOn (X' T) (Icc (d.a₀-r) (d.a₀+r)) ∧
    deriv (X' T) a = 0 ∧ deriv (deriv (X' T)) a = 0 ∧
    deriv (deriv (deriv (X' T))) a = deriv (deriv (J' T)) a ∧
    0 < deriv (deriv (deriv (X' T))) a ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Ioo (d.a₀-r) (d.a₀+r),
      |X' T y - X' T a - deriv (deriv (J' T)) a / 6 * (y-a)^3| ≤ M*|y-a|^4

theorem PlaneCusp.location {x : ℝ} (h : PlaneCusp d i b E δ r g ε T C S R U X a x) :
    |T-d.time ε| + |a-d.a₀| + |x-d.position ε| ≤ C*ε ∧
    |a-(d.a₀+ε*d.β)| ≤ C*ε^2 ∧ Singular U X a T x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,rfl,_,_,_,_,sing,_⟩ := h
  exact ⟨hc.location,hc.shift,sing⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.actual_incoming
#print axioms MHDFourCusp.MHD.General.physical_singular
#print axioms MHDFourCusp.MHD.General.PlaneCusp.location
