import FullCuspArcStep
import FullCuspPastUpper

/-!
# Continuation of each causal curve to the initial slice

The endpoint condition in a development applies to left-open curves,
even if the missing endpoint is at time zero. For the intrinsic cone it
implies an extension of the entire given curve, including its prescribed
final part. First take the left limit. Then attach an arc from the initial
slice to that limit. A bound on the compact image of the completed final
part suffices for the absolute continuity of the concatenation.
-/

namespace Cusp.FullBoundary
open Set Filter Cartesian MeasureTheory
open scoped Topology
noncomputable section

variable {n : ℕ} {E : Type} {B : E → Set (Space n)} {u : Space n → E}
    {S : Set (Space n)} {γ : ℝ → Space n} {a b : ℝ}

/-- All positive-time portions of the original curve must be preserved. -/
def ReachesInitial (B : E → Set (Space n)) (u : Space n → E) (S : Set (Space n)) : Prop :=
  ∀ ⦃γ : ℝ → Space n⦄ ⦃a b : ℝ⦄, 0 ≤ a → a < b → Arc B u γ a b →
    MapsTo γ (Ioc a b) S → ∃ η : ℝ → Space n,
      EqOn η γ (Ioc a b) ∧ MapsTo η (Icc 0 b) S ∧ time n (η 0) = 0 ∧
      ContinuousOn η (Icc 0 b) ∧ Arc B u η 0 b

theorem ReachesInitial.complete (h : ReachesInitial B u S) : CompletePast B u S := by
  intro γ a b ha hab arc live
  obtain ⟨η,agree,inside,_,cont,_⟩ := h ha hab arc live
  have atA : a ∈ Icc 0 b := ⟨ha,hab.le⟩
  refine ⟨η a,inside atA,?_⟩
  have right : 𝓝[>] a ≤ 𝓝[Icc 0 b] a := by
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab)
      (fun _ h => ⟨ha.trans h.1.le,h.2⟩))
  exact ((cont a atA).tendsto.mono_left right).congr'
    (eventually_of_mem (Ioc_mem_nhdsGT hab) (fun _ h => agree h))

/-- Assign the limiting value at the missing time. No use is made of
the original function's arbitrary value at that time. -/
theorem Arc.with_endpoint (arc : Arc B u γ a b) (hab : a < b)
    {q : Space n} (lim : Tendsto γ (𝓝[>] a) (𝓝 q)) :
    ∃ η : ℝ → Space n, EqOn η γ (Ioc a b) ∧ η a = q ∧ time n q = a ∧
      ContinuousOn η (Icc a b) ∧ Arc B u η a b := by
  let η := fun t : ℝ => if a < t then γ t else q
  have base : η a = q := if_neg (lt_irrefl _)
  have agree : EqOn η γ (Ioc a b) := fun _ h => if_pos h.1
  have germ {t : ℝ} (ht : a < t) : η =ᶠ[𝓝 t] γ :=
    eventually_of_mem (lt_mem_nhds ht) (fun _ h => if_pos h)
  have cc : ContinuousOn η (Ioc a b) := arc.cont.congr agree
  refine ⟨η,agree,base,?_,?_,⟨cc,?_,?_,?_⟩⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (((time n).continuous.tendsto q).comp lim)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioc_mem_nhdsGT hab) arc.time_eq)
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|lt
    · apply (continuousWithinAt_Icc_iff_Ici hab).mpr
      apply continuousWithinAt_Ioi_iff_Ici.mp
      rw [ContinuousWithinAt,base]
      exact lim.congr' (eventually_of_mem (Ioc_mem_nhdsGT hab) (fun _ h => (agree h).symm))
    apply (cc t ⟨lt,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lt),self_mem_nhdsWithin] with s hs hi
    exact ⟨hs,hi.2⟩
  · intro t ht
    rw [agree ht,arc.time_eq _ ht]
  · intro r s hr hrs hs
    have der : EqOn (deriv η) (deriv γ) (uIcc r s) := by
      rw [uIcc_of_le hrs]
      exact fun _ h => (germ (hr.trans_le h.1)).deriv_eq
    obtain ⟨int,eq⟩ := arc.ac r s hr hrs hs
    rw [agree ⟨hr.trans_le hrs,hs⟩,agree ⟨hr,hrs.trans hs⟩,intervalIntegral.integral_congr der]
    refine ⟨int.congr ?_,eq⟩
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact (der (uIoc_subset_uIcc ht)).symm
  · filter_upwards [arc.speed] with t ht hi
    rw [(germ hi.1).deriv_eq,agree ⟨hi.1,hi.2.le⟩]
    exact ht hi

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {P : Problem n E} {M : E → LocalEnergy.Form E}

/-- Every prescribed final segment extends all the way to the initial
slice for the state-dependent cone of the symmetrized system. -/
theorem Development.reaches_initial (d : Development P)
    (sys : Branch.Symmetric P.A P.D M P.Ω)
    (intrinsic : ∀ v ∈ P.Ω, P.B v = propagation P M v) :
    ReachesInitial P.B d.sol d.dom := by
  intro γ a b ha hab arc live
  obtain ⟨q,hq,lim⟩ := d.complete ha hab arc live
  obtain ⟨η,agree,base,tq,cont,finalArc⟩ := arc.with_endpoint hab lim
  have inside : MapsTo η (Icc a b) d.dom := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|lt
    · rwa [base]
    rw [agree ⟨lt,ht.2⟩]
    exact live ⟨lt,ht.2⟩
  rcases ha.eq_or_lt with rfl|positive
  · exact ⟨η,agree,inside,by rw [base,tq],cont,finalArc⟩
  have vel := intrinsic_regular sys intrinsic
  obtain ⟨r,hr,tr⟩ := past_slice sys intrinsic d q hq (past_compact vel d q hq)
    0 ⟨le_rfl,d.nonneg hq⟩
  rcases hr with rfl|⟨β,c,_,_,start,stop,tc,cb,hβ⟩
  · exact False.elim (positive.ne (tr.symm.trans tq))
  have cz : c = 0 := tc.symm.trans ((congrArg (time n) start).trans tr)
  subst c
  rw [tq] at stop cb hβ
  have ib : MapsTo β (Icc 0 a) d.dom := cannot_exit d.relative d.complete le_rfl hβ cb tc
    (stop.symm ▸ hq) (fun _ _ _ => rfl)
  obtain ⟨L,_,bound,_⟩ := vel.region d (η '' Icc a b)
    (isCompact_Icc.image_of_continuousOn cont) (image_subset_iff.mpr inside)
  obtain ⟨joined,cc⟩ := hβ.join finalArc cb cont
    (fun _ h => bound _ (mem_image_of_mem _ (Ioc_subset_Icc_self h)))
    (stop.trans base.symm) positive hab
  refine ⟨_,?_,?_,?_,cc,joined⟩
  · intro t ht
    exact (if_neg (not_le.mpr ht.1)).trans (agree ht)
  · intro t ht
    change (if t ≤ a then β t else η t) ∈ d.dom
    split
    · exact ib ⟨ht.1,by assumption⟩
    · exact inside ⟨le_of_not_ge (by assumption),ht.2⟩
  · simpa only [if_pos positive.le] using tc

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.ReachesInitial.complete
#print axioms Cusp.FullBoundary.Development.reaches_initial
