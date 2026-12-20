import ContactPath
import LimitContact

/-!
# Contact paths in the limit and failure of local continuation

Choose the subsequence of times, labels and paths before choosing a
limiting field. Convergence of the spatial derivatives at each fixed
time and longitudinal position suffices to pass the gradient bounds
to the limit. Finally the Lipschitz bound gives a terminal position
where no local C¹ extension can agree with the field from the left.
-/
namespace Cusp.StripNorm
open Set Filter Chain SimpleWave Strip
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ}

def SingularPath (ax : Axes e t a y θ l lo up R) (field : D → E)
    (t₀ T ε m₀ M₀ B Lp : ℝ) : Prop :=
  ∃ z : Icc lo up, ∃ X : ℝ → ℝ,
    (∀ v ∈ Ico t₀ T, |X v| ≤ B) ∧
    (∀ v ∈ Ico t₀ T, ∀ u ∈ Ico t₀ T, |X v-X u| ≤ Lp*|v-u|) ∧
    CuspBounds t₀ T ε m₀ M₀ X (fun v x => directional e a field (ax.labelLine v z x)) ∧
    Tendsto (fun v => ‖directional e a field (ax.labelLine v z (X v))‖) (𝓝[<] T) atTop

variable {t₀ T tstar r δ Δ ε m₀ M₀ B Lp : ℝ}

set_option maxHeartbeats 1800000 in
theorem path_limit (ax : Axes e t a y θ l lo up R)
    (hδ : 0 < δ) (hε : 0 < ε) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀)
    (Tᵢ : ℕ → ℝ) (Uᵢ : ℕ → D → E)
    (htime : ∀ i, Tᵢ i ∈ Icc (t₀+δ) r) (err : ∀ i, |Tᵢ i-tstar| ≤ Δ)
    (bounds : ∀ i, ContactPath ax (Uᵢ i) t₀ (Tᵢ i) ε m₀ M₀ B Lp) :
    ∃ (φ : ℕ → ℕ) (T : ℝ), StrictMono φ ∧ T ∈ Icc (t₀+δ) r ∧ |T-tstar| ≤ Δ ∧
      Tendsto (Tᵢ ∘ φ) atTop (𝓝 T) ∧ ∀ field : D → E,
      (∀ v ∈ Ico t₀ T, ∀ (zᵢ : ℕ → Icc lo up) z, Tendsto zᵢ atTop (𝓝 z) →
        ∀ x : ℝ, Tendsto (fun i => directional e a (Uᵢ (φ i)) (ax.labelLine v (zᵢ i) x))
          atTop (𝓝 (directional e a field (ax.labelLine v z x)))) →
      SingularPath ax field t₀ T (ε/2) m₀ M₀ B Lp := by
  choose zᵢ Xᵢ data using bounds
  obtain ⟨φ,T,z,X,mono,time,lim,labels,paths⟩ :=
    limit_contact Tᵢ zᵢ Xᵢ hδ htime (fun i => (data i).1) (fun i => (data i).2.1)
  have error : |T-tstar| ≤ Δ :=
    le_of_tendsto (lim.sub_const tstar).abs (Eventually.of_forall fun i => err (φ i))
  have valid (v : ℝ) (hv : v ∈ Ico t₀ T) : ∀ᶠ i in atTop, v ∈ Ico t₀ (Tᵢ (φ i)) :=
    (lim.eventually (lt_mem_nhds hv.2)).mono fun _ hi => ⟨hv.1,hi⟩
  refine ⟨φ,T,mono,time,error,lim,?_⟩
  intro field jets
  refine ⟨z,X,?_,?_,?_⟩
  · intro v hv
    apply le_of_tendsto (paths v hv).abs
    exact (valid v hv).mono fun i hi => (data (φ i)).1 v hi
  · intro v hv u hu
    apply le_of_tendsto ((paths v hv).sub (paths u hu)).abs
    filter_upwards [valid v hv,valid u hu] with i hi hj
    exact (data (φ i)).2.1 v hi u hj
  · have hT := (lt_add_of_pos_right t₀ hδ).trans_le time.1
    let Hᵢ := fun (i : ℕ) (v x : ℝ) =>
      directional e a (Uᵢ (φ i)) (ax.labelLine v (zᵢ (φ i)) x)
    exact finite_cusp (Hᵢ := Hᵢ) (Xᵢ := Xᵢ ∘ φ) hT hε hm₀ hM₀ lim paths
      (fun v hv => jets v hv _ _ labels) (fun i => (data (φ i)).2.2)

variable {ax : Axes e t a y θ l lo up R} {field : D → E}

set_option maxHeartbeats 1800000 in
theorem SingularPath.no_extension (path : SingularPath ax field t₀ T ε m₀ M₀ B Lp)
    (hT : t₀ < T) :
    ∃ z : Icc lo up, ∃ p : ℝ, |p| ≤ B ∧ ∀ V : D → E,
      ContDiffAt ℝ 1 V (ax.labelLine T z p) →
      ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z p), θ x ∈ Ioo t₀ T → V x = field x) := by
  obtain ⟨z,X,bounded,lip,_,blowup⟩ := path
  have step (v : ℝ) (hv : v ∈ Ico t₀ T) (u : ℝ) (hu : u ∈ Icc t₀ v) (_ : Unit) :
      ‖X v-X u‖ ≤ Lp*(v-u) := by
    have bound := lip v hv u ⟨hu.1,hu.2.trans_lt hv.2⟩
    rw [Real.norm_eq_abs]
    rwa [abs_of_nonneg (sub_nonneg.mpr hu.2)] at bound
  obtain ⟨P,converges,_⟩ := uniform_trace (F := fun v (_ : Unit) => X v)
    («ω» := fun v => Lp*v) hT (continuous_const.mul continuous_id) (mul_zero Lp) step
  let p := P ()
  have limit : Tendsto X (𝓝[<] T) (𝓝 p) := converges.tendsto_at ()
  have hp : |p| ≤ B := by
    apply le_of_tendsto limit.abs
    filter_upwards [Ico_mem_nhdsLT hT] with v hv
    exact bounded v hv
  let Y := fun v => ax.labelLine v z (X v)
  let x₀ := ax.labelLine T z p
  have clock : Tendsto (fun v : ℝ => v) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have points : Tendsto (fun v => ax.point v z) (𝓝[<] T) (𝓝 (ax.point T z)) :=
    (ax.continuous.tendsto (T,z)).comp (clock.prodMk_nhds tendsto_const_nhds)
  have curve : Tendsto Y (𝓝[<] T) (𝓝 x₀) :=
    points.add ((limit.sub ((l.continuous.tendsto _).comp points)).smul tendsto_const_nhds)
  refine ⟨z,p,hp,?_⟩
  intro V regular same
  have cont : ContinuousAt (directional e a V) x₀ :=
    ((regular.fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := e a))).continuousAt
  have agree : ∀ᶠ v in 𝓝[<] T, V =ᶠ[𝓝 (Y v)] field := by
    filter_upwards [Ioo_mem_nhdsLT hT,curve.eventually (eventually_eventually_nhds.mpr same)]
      with v hv local_eq
    have inside : θ (Y v) ∈ Ioo t₀ T := by
      rw [show θ (Y v) = v from (ax.labelLine_coord v z (X v)).1]
      exact hv
    filter_upwards [local_eq,(θ.continuous.tendsto _).eventually (isOpen_Ioo.mem_nhds inside)]
      with x hx ht
    exact hx ht
  have finite : Tendsto (fun v => ‖directional e a field (Y v)‖) (𝓝[<] T)
      (𝓝 ‖directional e a V x₀‖) := by
    apply (cont.tendsto.comp curve).norm.congr'
    filter_upwards [agree] with v hv
    exact congrArg norm (Germ.mixed_eventuallyEq e [a] hv).eq_of_nhds
  let C := ‖directional e a V x₀‖+1
  obtain ⟨v,hv,large⟩ := ((finite.eventually (gt_mem_nhds
    (show ‖directional e a V x₀‖ < C from lt_add_of_pos_right _ one_pos))).and
    (blowup.eventually (eventually_ge_atTop C))).exists
  exact (not_le.mpr hv) large

end Cusp.StripNorm
