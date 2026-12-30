import MHDFourCusp.FirstPlane

/-!
# The actual zero label and the position on the last plane strip

Formation and Hit may have chosen different total extensions. Identify
their zero labels by uniqueness of the left limit before using the
two-sided quadratic bound. The longitudinal displacement along that
same ray is estimated up to its physical endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.RegularCost.Horizontal
open MHD MHD.Linearized PlaneRays PlaneFlow Regional Set Filter Topology Family
open scoped ContDiff

variable {D r ε s b : ℝ} {U : PlaneRays.Profile}
    {T : ℝ → ℝ} {C τ a x : Family → ℝ} {i : Family}

theorem anchor_inside (g : Ready ε 1 D r C T U τ a x) (i : Family) :
    a i ∈ Ioo (firstLabel i-r) (firstLabel i+r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (g.formation.hit i).trace
  exact hit.interior

theorem band_admissible (g : Ready ε 1 D r C T U τ a x)
    (hb : b ∈ Icc (firstLabel i-r) (firstLabel i+r)) : |b| ≤ 18 := by
  have left := (abs_le.mp (first_label_bound i)).1
  have right := (abs_le.mp (first_label_bound i)).2
  exact abs_le.mpr ⟨by linarith only [left,g.small,hb.1],by linarith only [right,g.small,hb.2]⟩

theorem quadratic_at (g : Ready ε 1 D r C T U τ a x)
    (hs : s ∈ Ico ((timingData i).time ε-1) (τ i))
    (hb : b ∈ Icc (firstLabel i-r) (firstLabel i+r)) :
    let m := min ((timingData i).k/2) ((timingData i).curvature/4)
    let M := max (3*(timingData i).k/2) (3*(timingData i).curvature/4)
    m*(ε*(τ i-s)+(b-a i)^2) ≤ Interaction.spacing (X U i) (s,b) ∧
    Interaction.spacing (X U i) (s,b) ≤ M*(ε*(τ i-s)+(b-a i)^2) := by
  obtain ⟨J,Y,v,G,A,a',_,_,past,_,reg,cusp,_⟩ := g.formation.formation i
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_,_,incoming⟩ := (g.formation.hit i).trace
  have mem := Ioo_subset_Icc_self hit.interior
  have lim : Tendsto (fun t => J t (a i)) (𝓝[<] (τ i)) (𝓝 (J (τ i) (a i))) := by
    have ht : Tendsto id (𝓝[<] (τ i)) (𝓝 (τ i)) := nhdsWithin_le_nhds
    refine (reg.base.vertical mem _ (right_mem_Icc.mpr reg.base.start.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩)
    exact eventually_of_mem (Ioo_mem_nhdsLT reg.base.start) fun _ h => Ioo_subset_Icc_self h
  have hz : J (τ i) (a i) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq lim incoming.vanishes ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [past.spacing t ht]
    rfl
  have eq : a i = a' := cusp.unique _ mem hz
  have result := cusp.quadratic reg g.formation.endpoints.separation.positive
    (Ico_subset_Icc_self hs) hb
  rw [past.spacing s hs.2,← eq] at result
  exact result

theorem along_anchor (g : Ready ε 1 D r C T U τ a x) (hs : s ∈ Ico 0 (τ i)) :
    |X U i (s,a i)-x i| ≤ 2*(τ i-s) := by
  let f := fun t => X U i (t,a i)
  let v := fun t => PlaneRays.speed U i (t,f t)
  have hit := g.formation.hit i
  have ht : Tendsto id (𝓝[<] (τ i)) (𝓝 (τ i)) := nhdsWithin_le_nhds
  have hx : Tendsto f (𝓝[<] (τ i)) (𝓝 (x i)) := hit.singular.1.snd_nhds
  have hb : |a i| ≤ 18 := band_admissible g (Ioo_subset_Icc_self (anchor_inside g i))
  have traj (t : ℝ) (h : t ∈ Ico 0 (τ i)) : HasDerivAt f (v t) t :=
    (g.formation.attained i t (a i) h hb).travel.ode
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := f s)).sub hx).abs
    ((tendsto_const_nhds (x := (2:ℝ))).mul (ht.sub_const s)) ?_
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  have sub : Icc s t ⊆ Ico 0 (τ i) := fun _ h => ⟨hs.1.trans h.1,h.2.trans_lt ht.2⟩
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope f v ht.1
    (fun y hy => (traj y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => traj y (sub (Ioo_subset_Icc_self hy)))
  have speed : |v w| ≤ 2 :=
    (g.formation.background.bound i _
      (g.formation.attained i w (a i) (sub (Ioo_subset_Icc_self hw)) hb).below).le
  rw [he,abs_div,abs_of_pos (sub_pos.mpr ht.1),div_le_iff₀ (sub_pos.mpr ht.1),
    abs_sub_comm] at speed
  exact speed

end MHDFourCusp.RegularCost.Horizontal
end
#print axioms MHDFourCusp.RegularCost.Horizontal.quadratic_at
#print axioms MHDFourCusp.RegularCost.Horizontal.along_anchor
