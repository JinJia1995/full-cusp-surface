import EarlyJets
import PreLabel
import SliceNorm

/-!
# Spatial energy of the plane solution before the restart

Follow the two characteristics starting at the ends of the nonconstant
part of the initial profile. They remain in a fixed bounded interval
throughout the range of the time change. Strict monotonicity prevents
the labels of distant points from crossing these characteristics. On each
tail the solution and the initial profile therefore have equal germs.
-/
namespace Cusp.Reg
open Set Filter SimpleWave Strip StripNorm Normal Entry Chain Weights MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ α h : ℝ}

theorem pre_background_exterior (θ l : D →L[ℝ] ℝ) (wave : Datum b A f w x₀)
    (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1) (hh : h ∈ Ico 0 (Plane.T w x₀))
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y) :
    ∃ d : ℝ, ∀ x, d < |l x| → f ∘ preLabel w x₀ α h θ l =ᶠ[𝓝 x] f ∘ l := by
  obtain ⟨r,flat⟩ := stationary
  have traj (a : ℝ) : Continuous (fun s => Plane.X w s a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have compact : IsCompact (Icc (-α) (Plane.T w x₀)) := isCompact_Icc
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn
    ((traj r).prodMk (traj (-r))).continuousOn
  let d := max r B
  refine ⟨d,?_⟩
  intro x hx
  filter_upwards [(l.continuous.abs.tendsto x).eventually (lt_mem_nhds hx)] with u hu
  let s := preTime α (Plane.T w x₀) h (θ u)
  let q := preLabel w x₀ α h θ l u
  have hs : s ∈ Ioo (-α) (Plane.T w x₀) := preTime_range ha hh _
  have inv := pre_inverse wave.compression ha upper hs
  have mono : StrictMono (Plane.X w s) := strictMono_of_deriv_pos fun p => by
    rw [(wave.compression.hasDerivAt_X s p).deriv]
    exact inv.2 p
  have root : Plane.X w s q = l u := Function.rightInverse_invFun inv.1.2 (l u)
  have size := hB s (Ioo_subset_Icc_self hs)
  change ‖(Plane.X w s r,Plane.X w s (-r))‖ ≤ B at size
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at size
  have right : Plane.X w s r ≤ d := (le_abs_self _).trans (size.1.trans (le_max_right _ _))
  have left : -Plane.X w s (-r) ≤ d := (neg_le_abs _).trans (size.2.trans (le_max_right _ _))
  change d < |l u| at hu
  rw [abs_eq_max_neg,lt_max_iff] at hu
  change f q = f (l u)
  apply flat
  rcases hu with pos | neg
  · have hp : Plane.X w s r < Plane.X w s q := by rw [root]; exact right.trans_lt pos
    exact Or.inl ⟨(mono.lt_iff_lt.mp hp).le,(le_max_left _ _).trans pos.le⟩
  · have hp : Plane.X w s q < Plane.X w s (-r) := by rw [root]; linarith only [neg,left]
    exact Or.inr ⟨(mono.lt_iff_lt.mp hp).le,by linarith only [neg,show r ≤ d from le_max_left _ _]⟩

variable [Fintype κ] [DecidableEq κ] {n : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

theorem early_background (ax : Axes e t a y θ l lo up R)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (wave : Datum b A f w x₀) (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (hh : h ∈ Ico 0 (Plane.T w x₀))
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y) :
    ∃ A₀ : ℝ, (∀ v ∈ Icc 0 h, Integrable (fun z => spatialDensity e t (2*sob (n+1)+1)
      (f ∘ preLabel w x₀ α h θ l) (f ∘ l) (ax.cylinder v z)) m) ∧
      ∀ v ∈ Icc 0 h, (∫ z, spatialDensity e t (2*sob (n+1)+1)
        (f ∘ preLabel w x₀ α h θ l) (f ∘ l) (ax.cylinder v z) ∂m) ≤ A₀ := by
  let V := f ∘ preLabel w x₀ α h θ l
  let g := f ∘ l
  let N := 2*sob (n+1)+1
  have sg : ContDiff ℝ ∞ g := wave.smooth.comp l.contDiff
  have sV : ContDiff ℝ ∞ V := by
    have label := preLabel_smooth (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) wave.speed wave.compression ha upper hh
    have coord : ContDiff ℝ ∞ (fun u => (θ u,l u)) := θ.contDiff.prodMk l.contDiff
    have eq : preLabel w x₀ α h θ l = preLabel w x₀ α h (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ (fun u => (θ u,l u)) := by
      funext u
      rfl
    unfold V
    rw [eq]
    exact wave.smooth.comp (label.comp coord)
  obtain ⟨d,far⟩ := pre_background_exterior θ l wave ha upper hh stationary
  have agree (v : ℝ) (z) (hz : z ∉ centerSet lo up 0 (d/3)) :
      V =ᶠ[𝓝 (ax.cylinder v z)] g := by
    apply far
    rw [(ax.cylinder_coord v z).2]
    have out : 3*(d/3) < |z.1-0| := lt_of_not_ge hz
    rw [sub_zero] at out
    linarith only [out]
  have zero (v : ℝ) :
      (fun z => spatialDensity e t N g g (ax.cylinder v z)) = fun _ => (0 : ℝ) := by
    funext z
    simp [spatialDensity]
  have finite (v : ℝ) : Integrable (fun z => spatialDensity e t N g g (ax.cylinder v z)) m := by
    rw [zero]
    exact integrable_zero _ _ _
  obtain ⟨M,_,_,jets⟩ := center_mass ax m 0 h 0 (d/3) V sV
  obtain ⟨B,bound⟩ := slice_norm ax m 0 h 0 (d/3) g sg M 0
  refine ⟨B,?_,?_⟩
  · intro v _
    have cont : Continuous (ax.cylinder v) :=
      ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
    exact integrable_of_exterior e t N m _ cont V g g sV sg sg
      (center_compact lo up 0 (d/3)) (agree v) (finite v)
  · intro v hv
    apply bound v hv V g sV sg (agree v) (finite v) _ (jets v hv)
    rw [zero, integral_zero]

end Cusp.Reg
