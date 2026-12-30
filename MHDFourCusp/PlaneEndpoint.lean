import MHDFourCusp.LabelExpansion
import MHDFourCusp.TopTrace
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.Deriv

/-!
# Location and derivatives at the first zero of one family

The scalar G is the genuine nonlinearity coefficient along the flow.
Its value at the constant state is g. The remaining waves contribute
J A to the spacing equation. All expansions are required only at times
strictly below T. We pass to the limit before imposing the two zero
conditions. This computes the time derivative from the physical side.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact
noncomputable section

/-- Estimates and the exact spacing equation in the open strip. -/
structure Jets (d : Profile) (D g ε t a : ℝ) (J v G A : Scalar) : Prop where
  first : d.First D ε t a (deriv (J t) a)
  second : d.Second D ε t a (deriv (deriv (J t)) a)
  rate : d.TimeRate D ε a (deriv (fun s => J s a) t)
  wave : d.Wave g D ε a (v t a)
  ode : HasDerivAt (fun s => J s a) (G t a * v t a + J t a * A t a) t

/-- A common strip with traces. Differentiability of the top in time
is deliberately absent, as is any formula at a zero of the spacing. -/
structure JetRegion (d : Profile) (S : Set ℝ) (D δ r g ε T : ℝ) (U : Set (ℝ × ℝ))
    (J X v G A : Scalar) : Prop where
  base : d.Region S D δ r ε T U J X
  jets : ∀ t ∈ Ioo (d.time ε - δ) T, ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), d.Jets D g ε t a J v G A
  label : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), DifferentiableAt ℝ (J T) a
  first : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r),
    Tendsto (fun s => deriv (J s) a) (𝓝[<] T) (𝓝 (deriv (J T) a))
  second : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r),
    Tendsto (fun s => deriv (deriv (J s)) a) (𝓝[<] T) (𝓝 (deriv (deriv (J T)) a))
  wave : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), Tendsto (fun s => v s a) (𝓝[<] T) (𝓝 (v T a))
  coef : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), Tendsto (fun s => G s a) (𝓝[<] T) (𝓝 (G T a))
  weak : ∀ a ∈ Ioo (d.a₀-r) (d.a₀+r), Tendsto (fun s => A s a) (𝓝[<] T) (𝓝 (A T a))

variable {d : Profile} {S : Set ℝ} {D δ r g ε T a : ℝ} {U : Set (ℝ × ℝ)}
  {J X v G A : Scalar}

theorem Region.top (h : d.Region S D δ r ε T U J X) :
    |T - d.time ε| ≤ δ := by
  rw [abs_le]
  constructor <;> linarith only [h.start,h.cap]

theorem Region.mem (h : d.Region S D δ r ε T U J X)
    (ha : a ∈ Ioo (d.a₀-r) (d.a₀+r)) : a ∈ S :=
  h.labels (d.time ε-δ,a) (h.common ⟨left_mem_Ico.mpr h.start,Ioo_subset_Icc_self ha⟩)

theorem Region.slice (h : d.Region S D δ r ε T U J X)
    {t : ℝ} (ht : t ∈ Icc (d.time ε - δ) T) :
    ContinuousOn (J t) (Icc (d.a₀-r) (d.a₀+r)) :=
  h.closedJ.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hb => ⟨ht,hb⟩)

theorem Region.vertical (h : d.Region S D δ r ε T U J X)
    (ha : a ∈ Icc (d.a₀-r) (d.a₀+r)) :
    ContinuousOn (fun s => J s a) (Icc (d.time ε - δ) T) :=
  h.closedJ.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,ha⟩)

/-- Transfer to the top, keeping the one-sided time derivative. -/
theorem JetRegion.terminal (h : d.JetRegion S D δ r g ε T U J X v G A)
    (ha : a ∈ Ioo (d.a₀-r) (d.a₀+r)) :
    d.First D ε T a (deriv (J T) a) ∧ d.Second D ε T a (deriv (deriv (J T)) a) ∧
    d.Wave g D ε a (v T a) ∧ d.TimeRate D ε a (G T a * v T a + J T a * A T a) ∧
    HasDerivWithinAt (fun s => J s a) (G T a * v T a + J T a * A T a) (Iic T) T := by
  have ht : Tendsto id (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have hi := Ioo_mem_nhdsLT h.base.start
  have hj : Tendsto (fun s => J s a) (𝓝[<] T) (𝓝 (J T a)) := by
    refine (h.base.vertical (Ioo_subset_Icc_self ha) _ (right_mem_Icc.mpr h.base.start.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩)
    exact eventually_of_mem hi fun _ hs => Ioo_subset_Icc_self hs
  have hr : Tendsto (fun s => deriv (fun t => J t a) s) (𝓝[<] T)
      (𝓝 (G T a * v T a + J T a * A T a)) := by
    refine (((h.coef a ha).mul (h.wave a ha)).add (hj.mul (h.weak a ha))).congr' ?_
    exact eventually_of_mem hi fun s hs => (h.jets s hs a ha).ode.deriv.symm
  have hmodel (p b q : ℝ) : Tendsto (fun s => ε*s*p + ε*b + ε^2*s*q) (𝓝[<] T)
      (𝓝 (ε*T*p + ε*b + ε^2*T*q)) :=
    (((ht.const_mul ε).mul_const p).add_const _).add ((ht.const_mul _).mul_const q)
  refine ⟨le_of_tendsto ((h.first a ha).sub (hmodel _ _ _)).abs ?_,
    le_of_tendsto ((h.second a ha).sub (hmodel _ _ _)).abs ?_,
    le_of_tendsto ((h.wave a ha).sub_const _).abs ?_,
    le_of_tendsto (hr.sub_const _).abs ?_, ?_⟩
  · exact eventually_of_mem hi fun s hs => (h.jets s hs a ha).first
  · exact eventually_of_mem hi fun s hs => (h.jets s hs a ha).second
  · exact eventually_of_mem hi fun s hs => (h.jets s hs a ha).wave
  · exact eventually_of_mem hi fun s hs => (h.jets s hs a ha).rate
  · exact hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun s hs => (h.jets s hs a ha).ode.differentiableAt.differentiableWithinAt)
      (hj.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)) hi hr

/-- The constants in the endpoint expansions are uniform in the region.
The scalar G here is evaluated at the actual state at the endpoint. -/
structure Cusp (d : Profile) (δ r g ε T C : ℝ) (J X v G : Scalar) (a : ℝ) : Prop where
  early : T < d.time ε + δ
  interior : a ∈ Ioo (d.a₀-r) (d.a₀+r)
  location : |T - d.time ε| + |a - d.a₀| + |X T a - d.position ε| ≤ C*ε
  shift : |a - (d.a₀ + ε*d.β)| ≤ C*ε^2
  zero : J T a = 0
  stationary : deriv (J T) a = 0
  curvature : |deriv (deriv (J T)) a - d.curvature| ≤ C*ε
  positive : 0 < deriv (deriv (J T)) a
  slope : HasDerivWithinAt (fun s => J s a) (G T a * v T a) (Iic T) T
  negative : G T a * v T a < 0
  slope_error : |G T a * v T a + ε*d.k| ≤ C*ε^2
  nonzero : v T a ≠ 0
  amplitude : |v T a - ε*(d.P d.a₀ / g)| ≤ C*ε^2
  convex : StrictConvexOn ℝ (Icc (d.a₀-r) (d.a₀+r)) (J T)
  unique : ∀ b ∈ Icc (d.a₀-r) (d.a₀+r), J T b = 0 → b = a
  bending : ∀ t ∈ Ioc (d.time ε - δ) T, ∀ b ∈ Ioo (d.a₀-r) (d.a₀+r),
    d.curvature/2 ≤ deriv (deriv (J t)) b ∧ deriv (deriv (J t)) b ≤ 3*d.curvature/2
  compression : ∀ t ∈ Ioo (d.time ε - δ) T, ∀ b ∈ Ioo (d.a₀-r) (d.a₀+r),
    ε*d.k/2 ≤ -deriv (fun s => J s b) t ∧ -deriv (fun s => J s b) t ≤ 3*ε*d.k/2

/-- The radius is fixed before ε. No location, zero, or sign condition
on the terminal interval is an input. -/
theorem endpoint (d : Profile) (hS : IsCompact S) (hv : Convex ℝ S) (hm : d.a₀ ∈ S)
    (hB : ContDiff ℝ 2 d.B) (hQ : ContDiff ℝ 2 d.Q)
    (hg : g ≠ 0) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U J X v G A,
        d.JetRegion S D δ r g ε T U J X v G A → ∃ a, d.Cusp δ r g ε T C J X v G a := by
  obtain ⟨K,h⟩ := d.derivative_control hS hv hm hB hQ
  obtain ⟨r₀,h₀,hn⟩ := d.narrow h.bound
  refine ⟨r₀,h₀,?_⟩
  intro r hr hr₀
  obtain ⟨η,L,hbase⟩ := d.control hS hv hm
  obtain ⟨C,hC,hcontact⟩ := d.corrected_contact hS hv hm hD hδ hr
  let C₁ := d.firstCost K D δ C / d.curvature
  let C₂ := d.secondCost K D δ + d.τ*K*C
  let Cₜ := D+K+K*C
  let Cᵥ := D+K*C/|g|
  let M := C+|C₁|+|C₂|+|Cₜ|+|Cᵥ|
  have h₁p := abs_nonneg C₁
  have h₂p := abs_nonneg C₂
  have hₜp := abs_nonneg Cₜ
  have hᵥp := abs_nonneg Cᵥ
  have hc : C ≤ M := by unfold M; linarith
  have hc₁ : C₁ ≤ M := by unfold M; linarith [le_abs_self C₁]
  have hc₂ : C₂ ≤ M := by unfold M; linarith [le_abs_self C₂]
  have hcₜ : Cₜ ≤ M := by unfold M; linarith [le_abs_self Cₜ]
  have hcᵥ : Cᵥ ≤ M := by unfold M; linarith [le_abs_self Cᵥ]
  refine ⟨M, hC.trans_le hc, ?_⟩
  filter_upwards [hcontact, hbase.windows hD hδ hr, h.signs hD hδ (hn r hr₀),
    self_mem_nhdsWithin, (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds]
    with ε hcontact' hw hs he he'
  change 0 < ε at he
  intro T U J X v G A hreg
  obtain ⟨hcap,a,ha,hz,hz',hl⟩ := hcontact' _ _ _ _ hreg.base
  obtain ⟨w,_,hw₀,_,hwr,_,_,_,_,htr⟩ := hw
  have hsign (b : ℝ) (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) :=
    hs b (hreg.base.mem hb) (by rw [abs_le]; constructor <;> linarith only [hb.1,hb.2])
  have hcurv (t : ℝ) (ht : t ∈ Ioc (d.time ε - δ) T) (b : ℝ)
      (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) :
      d.curvature/2 ≤ deriv (deriv (J t)) b ∧ deriv (deriv (J t)) b ≤ 3*d.curvature/2 := by
    rcases ht.2.eq_or_lt with rfl|hlt
    · exact (hsign b hb).1 _ _ hreg.base.top (hreg.terminal hb).2.1
    · exact (hsign b hb).1 _ _ (hreg.base.within ⟨ht.1.le,hlt⟩)
        (hreg.jets t ⟨ht.1,hlt⟩ b hb).second
  have hpos (b : ℝ) (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) : 0 < deriv (deriv (J T)) b :=
    (half_pos d.curvature_pos).trans_le
      (hcurv T (right_mem_Ioc.mpr hreg.base.start) b hb).1
  have hu := (htr T U J X hreg.base).unique (by rw [hw₀,hwr]; exact hpos)
  simp only [Window.band,hw₀,hwr] at hu
  have has := hreg.base.mem ha
  have hnear : |a-d.a₀| ≤ C*ε := by
    linarith only [hl, abs_nonneg (T - d.time ε),
      abs_nonneg (X T a - d.position ε)]
  obtain ⟨h₁,h₂,hv',ht,hode⟩ := hreg.terminal ha
  rw [hz'] at h₁
  rw [hz, zero_mul, add_zero] at ht hode
  have hneg : G T a * v T a < 0 :=
    neg_pos.mp ((half_pos (mul_pos he d.k_pos)).trans_le ((hsign a ha).2 _ ht).1)
  refine ⟨a,hcap,ha,hl.trans (mul_le_mul_of_nonneg_right hc he.le),
    (h.label_shift has he hreg.base.top hnear h₁).trans
      (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)), hz, hz',
    (h.curvature_error has hD he he'.le hreg.base.top hnear h₂).trans
      (mul_le_mul_of_nonneg_right hc₂ he.le), hpos a ha, hode, hneg,
    (h.time_error has hD he he'.le hnear ht).trans
      (mul_le_mul_of_nonneg_right hcₜ (sq_nonneg _)), right_ne_zero_of_mul hneg.ne,
    (h.wave_error has he hnear hg hv').trans
      (mul_le_mul_of_nonneg_right hcᵥ (sq_nonneg _)), ?_, ?_, hcurv, ?_⟩
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (hreg.base.slice (right_mem_Icc.mpr hreg.base.start.le))
    rw [interior_Icc]
    exact hpos
  · exact fun b hb hbz => hu.unique ⟨hb,hbz⟩ ⟨Ioo_subset_Icc_self ha,hz⟩
  · exact fun t ht' b hb => (hsign b hb).2 _ (hreg.jets t ht' b hb).rate

end
end MHDFourCusp.Localization.Profile
