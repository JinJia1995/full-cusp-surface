import MHDFourCusp.TiltedMaterialNormal

/-!
# Uniform bounds on the differentiated correction form

The inverse is that of the time matrix K alone. Its derivative in
the label direction is L (∂S) L with L = K⁻¹ and K = I − S.
All constants are independent of the multiplier and of the normal
matrix gap. Only the normalized state comparison is used here.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

open PressureEnergy (Mat)

theorem inverse_hasD {K : Point → Mat} {K' : Mat} {x e : Point}
    (h : HasD x e K K') (hu : IsUnit (K x)) :
    let L := Ring.inverse (K x)
    HasD x e (Ring.inverse ∘ K) (-(L * K' * L)) := by
  intro L
  obtain ⟨u,hu⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hv : (↑u⁻¹ : Mat) = L := by
    unfold L
    rw [← hu, Ring.inverse_unit]
  rw [hu,hv] at hi
  have hf : HasD (K x) K' Ring.inverse (-(L * K' * L)) :=
    ⟨hi.differentiableAt, by rw [D,hi.fderiv]; rfl⟩
  exact hf.comp h

def inverseCost (A L : ℝ) := 2 * L * A

theorem inverse_norm {f : Fields} {p : Point} {a : Axis → ℝ} {A L : ℝ}
    (hu : f.U p ∈ Ω) (hs : ∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hA : ‖f.A p‖ ≤ A) (hL : 0 ≤ L) (hrev : ∀ z, ‖z‖^2 ≤ L * f.A p z z) :
    ‖Ring.inverse (f.lowerClockMatrix p a)‖ ≤ inverseCost A L := by
  let k := f.lowerClockMatrix p a
  let l := Ring.inverse k
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have hk : 0 ≤ inverseCost A L := by unfold inverseCost; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro z
  let v := l z
  have he : k v = z := (f.lowerClockMatrix_ringInverse p a hu hs ha z).2
  have h₀ : 0 ≤ f.A p v v := ConeSpeed.metric_nonneg hu _
  have h₁ : (9/16 : ℝ) * f.A p v v ≤ f.A p z v := by
    have h := f.lowerClockMatrix_coercive p a hu hs ha v
    change (9/16 : ℝ) * f.A p v v ≤ f.A p (k v) v at h
    rwa [he] at h
  have h₂ : f.A p v v ≤ 2 * (A * ‖z‖ * ‖v‖) := by
    linarith only [h₀,h₁,(le_abs_self _).trans (form_pair hA z v)]
  change ‖v‖ ≤ inverseCost A L * ‖z‖
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    exact mul_nonneg hk (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  rw [← sq]
  exact (hrev v).trans ((mul_le_mul_of_nonneg_left h₂ hL).trans_eq (by unfold inverseCost; ring))

private theorem zero_smul_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : (0:ℝ) • u + v = v := by rw [zero_smul,zero_add]

theorem correction_side (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (hb : t db = 0) (hg : ContDiffAt ℝ 2 g x)
    (hg₀ : ∀ᶠ z in 𝓝 x, D db g z = 0) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let a := lowerClockSlope t g
    let S := fun y => f.lowerSideMatrix (F y) (a y)
    G.FrameC1 p →
    HasD x db S (∑ i, a x i • partialD .a (f.D i) p) := by
  intro F p f a S hG
  have hF : HasD x db F db := by
    simpa only [F,affineClock,hg₀.self_of_nhds,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g x db
        (hg.differentiableAt (by decide)) hb).add (HasD.const x db d₀)
  have ha (i : Axis) : HasD x db (fun y => a y i) 0 := by
    have ht : HasD x db t 0 := ⟨t.differentiableAt, by rw [D,t.fderiv,hb]⟩
    have hz := (HasD.mixed hg (dy i) db).fixed 0 hg₀
    have hv := (HasD.mixed hg db (dy i)).change ((HasD.commute hg db (dy i)).trans hz)
    simpa only [a,lowerClockSlope,smul_eq_mul,zero_mul,mul_zero,add_zero] using ht.smul hv
  have hD (i : Axis) : HasD x db (f.D i ∘ F) (partialD .a (f.D i) p) :=
    by
      have hd : DifferentiableAt ℝ (f.D i) p := (hG.D i).differentiableAt le_rfl
      have hv := ((HasD.eval hd db).change (PressureEnergy.partial_eq hd .a).symm).comp hF
      exact hv
  exact HasD.sum (f := fun i y => a y i • f.D i (F y)) fun i =>
    ((ha i).smul (hD i)).change (zero_smul_add ((f.D i ∘ F) x) (a x i • partialD .a (f.D i) p))

theorem side_norm {a : Axis → ℝ} (ha : ∑ i, |a i| ≤ (1/4 : ℝ))
    {M : Axis → Mat} {P : ℝ} (h : ∀ i, ‖M i‖ ≤ P) :
    ‖∑ i, a i • M i‖ ≤ P := by
  have hP := (norm_nonneg (M 0)).trans (h 0)
  refine (norm_sum_le Finset.univ (fun i : Axis => a i • M i)).trans ?_
  calc
    _ ≤ ∑ i, |a i| * P := Finset.sum_le_sum fun i _ => scalar_le (E := Mat) le_rfl (h i)
    _ = (∑ i, |a i|) * P := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left hP (ha.trans (by norm_num))

def correctionCost (A P H L : ℝ) : ℝ :=
  let l := inverseCost A L
  A * (P*l) + (H * (P*l) + A * (P*l + P*(l*P*l)))

theorem correction_estimate {f : Fields} {F : Point → Point} {a : Point → Axis → ℝ}
    {x : Point} {A P H L : ℝ} (hA : ‖f.A (F x)‖ ≤ A)
    (hP : ‖f.lowerSideMatrix (F x) (a x)‖ ≤ P) :
    let S := fun y => f.lowerSideMatrix (F y) (a y)
    let k := fun y => f.lowerClockMatrix (F y) (a y)
    let l := Ring.inverse ∘ k
    let C := fun y => (f.A (F y)).comp ((S y).comp (l y))
    IsUnit (k x) → ‖l x‖ ≤ inverseCost A L →
    DifferentiableAt ℝ (f.A ∘ F) x → DifferentiableAt ℝ S x →
    ‖D db (f.A ∘ F) x‖ ≤ H → ‖D db S x‖ ≤ P →
    ‖C x‖ ≤ correctionCost A P H L ∧ ‖D db C x‖ ≤ correctionCost A P H L := by
  intro S k l C hk hL₀ hdA hdS hA' hS'
  have hnA := (norm_nonneg (f.A (F x))).trans hA
  have hnP := (norm_nonneg (S x)).trans hP
  have hnH := (norm_nonneg (D db (f.A ∘ F) x)).trans hA'
  have hnL := (norm_nonneg (l x)).trans hL₀
  let R := inverseCost A L
  have hv : HasD x db k (- D db S x) :=
    ((HasD.const x db (ContinuousLinearMap.id ℝ State)).sub
      (HasD.eval hdS db)).change (by rw [zero_sub])
  have hl := inverse_hasD hv hk
  let dl := -(l x * (- D db S x) * l x)
  have hdL : ‖dl‖ ≤ R * P * R := by
    unfold dl
    rw [norm_neg]
    change ‖((l x).comp (- D db S x)).comp (l x)‖ ≤ _
    exact compose_bound (compose_bound hL₀ (by rw [norm_neg]; exact hS')) hL₀
  have h₁ : ‖(S x).comp (l x)‖ ≤ P * R := compose_bound hP hL₀
  have h₂ : ‖(D db S x).comp (l x) + (S x).comp dl‖ ≤ P*R + P * (R*P*R) := by
    exact (norm_add_le ((D db S x).comp (l x)) ((S x).comp dl)).trans
      (add_le_add (compose_bound hS' hL₀) (compose_bound hP hdL))
  have he := apply_comp_derivative (A := f.A ∘ F) (HasD.eval hdA db)
    (apply_comp_derivative (A := S) (B := l) (HasD.eval hdS db) hl)
  have hC₀ : ‖C x‖ ≤ A * (P * R) := compose_bound hA h₁
  have hC₁ : ‖D db C x‖ ≤ H * (P*R) + A * (P*R + P*(R*P*R)) := by
    change ‖D db (fun y => (f.A ∘ F) y |>.comp ((S y).comp (l y))) x‖ ≤ _
    rw [he.value]
    exact (norm_add_le ((D db (f.A ∘ F) x).comp ((S x).comp (l x)))
      ((f.A (F x)).comp ((D db S x).comp (l x) + (S x).comp dl))).trans
      (add_le_add (compose_bound hA' h₁) (compose_bound hA h₂))
  exact ⟨hC₀.trans (le_add_of_nonneg_right (by positivity)),
    hC₁.trans (le_add_of_nonneg_left (by positivity))⟩

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

/-- The correction bounds use no freely chosen coefficient: they
follow from the physical metric derivative and the label-invariance
of the lapse in a neighborhood. -/
theorem TransportData.correction (d : TransportData q t d₀ g cut ν x m ε P A B K)
    {L H : ℝ} (hL : 0 ≤ L) (hg₀ : ∀ᶠ z in 𝓝 x, D db g z = 0) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    (∀ z, ‖z‖^2 ≤ L * f.A p z z) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    MetricDerivative G p H →
    CorrectionBounds G t d₀ g x (correctionCost A P H L) := by
  intro G F p f hrev hs hA
  let a := lowerClockSlope t g
  let S := fun y => f.lowerSideMatrix (F y) (a y)
  have hF : HasD x db F db := by
    simpa only [F,affineClock,d.normal,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g x db
        (d.diff.differentiableAt (by decide)) d.nm).add (HasD.const x db d₀)
  have hs₀ : ‖S x‖ ≤ P := side_norm d.slope (M := fun i => f.D i p) d.coeff.D
  have hS := correction_side G t d₀ g x d.nm d.diff hg₀ d.frame
  have hS' : ‖D db S x‖ ≤ P := by
    rw [hS.value]
    exact side_norm d.slope (M := fun i => partialD .a (f.D i) p) fun i =>
      (d.coeff.dD .a i).trans (mul_le_of_le_one_right (zero_le_one.trans d.coeff.one) d.small)
  have ha₀ : DifferentiableAt ℝ f.A p := d.frame.A.differentiableAt le_rfl
  have ha := ((HasD.eval (f := f.A) ha₀ db).change (PressureEnergy.partial_eq ha₀ .a).symm).comp hF
  have ha' : ‖D db (f.A ∘ F) x‖ ≤ H := by
    exact (congrArg (fun v : LocalEnergy.Form State => ‖v‖) ha.value).trans_le (hA .a)
  have hk := f.lowerClockMatrix_isUnit p (a x) d.frame.state hs d.slope
  have hL' := inverse_norm (f := f) d.frame.state hs d.slope d.metric hL hrev
  obtain ⟨h₁,h₂⟩ := correction_estimate (f := f) (F := F) (a := a) d.metric hs₀
    hk hL' ha.diff hS.diff ha' hS'
  exact ⟨h₁,h₂⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
