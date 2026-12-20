import CartesianCusp
import TerminalPosition

/-!
# The terminal point of a cusp on a Cartesian cylinder

The Lipschitz estimate gives a terminal position p for the center X of
the cusp. On the same transverse line we retain the two-sided estimates
around X, the divergent derivative at p, and the obstruction to a local
C¹ extension at the resulting spacetime point.
-/
namespace Cusp.Cartesian
open Set Filter StripNorm Chain
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : ℝ} {period : Fin n → ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {t₀ T ε m M B₁ Lp : ℝ} {U : Space n → E}

def TerminalCusp (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (U : Space n → E) (t₀ T ε m M B₁ Lp : ℝ) : Prop :=
  let ax := axes hr period hp
  ∃ z : Icc (lower R) (upper R period), ∃ p : ℝ, |p| ≤ B₁ ∧ ∃ X : ℝ → ℝ,
    (∀ t ∈ Ico t₀ T, |X t| ≤ B₁) ∧
    (∀ t ∈ Ico t₀ T, ∀ u ∈ Ico t₀ T, |X t-X u| ≤ Lp*|t-u|) ∧
    Tendsto X (𝓝[<] T) (𝓝 p) ∧
    (∀ t ∈ Ico t₀ T, |X t-p| ≤ Lp*(T-t)) ∧
    Tendsto (fun t => ax.labelLine t z (X t)) (𝓝[<] T) (𝓝 (ax.labelLine T z p)) ∧
    CuspBounds t₀ T ε m M X
      (fun t x => directional e (some 0) U (ax.labelLine t z x)) ∧
    (∀ t ∈ Ico t₀ T, m/(T-t) ≤ ‖directional e (some 0) U (ax.labelLine t z (X t))‖ ∧
      ‖directional e (some 0) U (ax.labelLine t z (X t))‖ ≤ M/(T-t)) ∧
    Tendsto (fun t => ‖directional e (some 0) U (ax.labelLine t z (X t))‖) (𝓝[<] T) atTop ∧
    (∀ᶠ t in 𝓝[<] T, m/(T-t + (Lp*(T-t))^((2:ℝ)/3)) ≤
      ‖directional e (some 0) U (ax.labelLine t z p)‖) ∧
    Tendsto (fun t => ‖directional e (some 0) U (ax.labelLine t z p)‖) (𝓝[<] T) atTop ∧
    ∀ G : Space n → E, ContDiffAt ℝ 1 G (ax.labelLine T z p) →
      ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z p), time n x ∈ Ioo t₀ T → G x = U x)

theorem no_extension_along {Y : ℝ → Space n} {x₀ : Space n}
    (hT : t₀ < T) (clock : ∀ t, time n (Y t) = t)
    (curve : Tendsto Y (𝓝[<] T) (𝓝 x₀))
    (blowup : Tendsto (fun t => ‖directional e (some 0) U (Y t)‖) (𝓝[<] T) atTop)
    (G : Space n → E) (regular : ContDiffAt ℝ 1 G x₀) :
    ¬ (∀ᶠ x in 𝓝 x₀, time n x ∈ Ioo t₀ T → G x = U x) := by
  intro same
  have cont : ContinuousAt (directional e (some 0) G) x₀ :=
    ((regular.fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := e (some 0)))).continuousAt
  have agree : ∀ᶠ t in 𝓝[<] T, G =ᶠ[𝓝 (Y t)] U := by
    filter_upwards [Ioo_mem_nhdsLT hT,curve.eventually (eventually_eventually_nhds.mpr same)]
      with t ht local_eq
    have inside : time n (Y t) ∈ Ioo t₀ T := (clock t).symm ▸ ht
    filter_upwards [local_eq,((time n).continuous.tendsto _).eventually
      (isOpen_Ioo.mem_nhds inside)] with x hx h
    exact hx h
  apply not_tendsto_nhds_of_tendsto_atTop blowup ‖directional e (some 0) G x₀‖
  apply (cont.tendsto.comp curve).norm.congr'
  filter_upwards [agree] with t ht
  exact congrArg norm (Germ.mixed_eventuallyEq e [some 0] ht).eq_of_nhds

theorem terminal_cusp (path : SingularPath (axes hr period hp) U t₀ T ε m M B₁ Lp)
    (hT : t₀ < T) (hε : 0 < ε) (hm : 0 < m) :
    TerminalCusp hr period hp U t₀ T ε m M B₁ Lp := by
  let ax := axes hr period hp
  obtain ⟨z,X,bound,lip,bounds,blowup⟩ := path
  have step (t : ℝ) (ht : t ∈ Ico t₀ T) (u : ℝ) (hu : u ∈ Icc t₀ t) (_ : Unit) :
      ‖X t-X u‖ ≤ Lp*(t-u) := by
    have le := lip t ht u ⟨hu.1,hu.2.trans_lt ht.2⟩
    rw [Real.norm_eq_abs]
    rwa [abs_of_nonneg (sub_nonneg.mpr hu.2)] at le
  obtain ⟨P,converges,rate⟩ := uniform_trace (F := fun t (_ : Unit) => X t)
    («ω» := fun t => Lp*t) hT (continuous_const.mul continuous_id) (mul_zero Lp) step
  let p := P ()
  have limit : Tendsto X (𝓝[<] T) (𝓝 p) := converges.tendsto_at ()
  have size : |p| ≤ B₁ := by
    apply le_of_tendsto limit.abs
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact bound t ht
  have close (t) (ht : t ∈ Ico t₀ T) : |X t-p| ≤ Lp*(T-t) := by
    rw [abs_sub_comm,← Real.norm_eq_abs]
    exact rate t ht ()
  let Y := fun t => ax.labelLine t z (X t)
  have clock (t : ℝ) : time n (Y t) = t := (ax.labelLine_coord t z (X t)).1
  have times : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have points : Tendsto (fun t => ax.point t z) (𝓝[<] T) (𝓝 (ax.point T z)) :=
    (ax.continuous.tendsto (T,z)).comp (times.prodMk_nhds tendsto_const_nhds)
  have curve : Tendsto Y (𝓝[<] T) (𝓝 (ax.labelLine T z p)) :=
    points.add ((limit.sub (((longitudinal n).continuous.tendsto _).comp points)).smul
      tendsto_const_nhds)
  obtain ⟨lowerAtPoint,diverges⟩ := fixed_blowup hT hε hm bounds lip limit
  refine ⟨z,p,size,X,bound,lip,limit,close,curve,bounds,?_,blowup,lowerAtPoint,diverges,
    no_extension_along hT clock curve blowup⟩
  intro t ht
  have center := bounds t ht (X t) (by simpa using hε.le)
  rw [sub_self,abs_zero,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0),add_zero] at center
  exact center

end
end Cusp.Cartesian
