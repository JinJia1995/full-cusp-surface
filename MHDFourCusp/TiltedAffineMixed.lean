import MHDFourCusp.TiltedMixedPrincipal

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open scoped ContDiff
open PressureRows (Chart D Axis dy clockChange HasD)
open Divergence (dt)

def affineClock (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (z : Point) : Point :=
  clockChange t dt g z + d₀

theorem actual_affine_clock_value_germs (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (i : Axis)
    (ht : t dt = 1) (hi : t (dy i) = 0)
    (hc : ContinuousAt (affineClock t d₀ g) x)
    (v : q.Valid (affineClock t d₀ g x))
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0) :
    D dt (nativeValue q ∘ affineClock t d₀ g) =ᶠ[𝓝 x]
      (fun z => g z • nativeRhs q (affineClock t d₀ g z)) ∧
    D (dy i) (nativeValue q ∘ affineClock t d₀ g) =ᶠ[𝓝 x]
      (fun z => nativeSide q i (affineClock t d₀ g z) +
        (t z * D (dy i) g z) • nativeRhs q (affineClock t d₀ g z)) := by
  have h (z : Point) (hgz : DifferentiableAt ℝ g z) (hzero : D dt g z = 0) :
      HasD z dt (affineClock t d₀ g) (g z • dt) := by
    simpa only [affineClock,add_zero] using
      (PressureRows.clockChange_time t dt g z hgz ht hzero).add (HasD.const z dt d₀)
  have hs (z : Point) (hgz : DifferentiableAt ℝ g z) :
      HasD z (dy i) (affineClock t d₀ g) (dy i + (t z * D (dy i) g z) • dt) := by
    simpa only [affineClock,add_zero] using
      (PressureRows.clockChange_side t dt g z (dy i) hgz hi).add (HasD.const z (dy i) d₀)
  have hboth := hg.and (hc.eventually (nativeValue_germ v i))
  constructor
  · exact hboth.mono fun z ⟨⟨hgz,hzero⟩,hp,htime,_⟩ => by
      have hv := (HasD.eval hp (g z • dt)).comp
        (z := z) (a := dt) (f := affineClock t d₀ g) (h z hgz hzero)
      have hx : D (g z • dt) (nativeValue q) (affineClock t d₀ g z) =
          g z • D dt (nativeValue q) (affineClock t d₀ g z) := by simp only [D,map_smul]
      exact hv.value.trans (hx.trans (congrArg (g z • ·) htime))
  · exact hboth.mono fun z ⟨⟨hgz,_⟩,hp,htime,hside⟩ => by
      have hv := (HasD.eval hp (dy i + (t z * D (dy i) g z) • dt)).comp
        (z := z) (a := dy i) (f := affineClock t d₀ g) (hs z hgz)
      have hx : D (dy i + (t z * D (dy i) g z) • dt) (nativeValue q) (affineClock t d₀ g z) =
          D (dy i) (nativeValue q) (affineClock t d₀ g z) +
            (t z * D (dy i) g z) • D dt (nativeValue q) (affineClock t d₀ g z) := by
        simp only [D,map_add,map_smul]
      exact hv.value.trans (hx.trans (by rw [htime,hside]))

theorem actual_affine_clock_mixed_word (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ)
    (x : Point) (i : Axis) (ht : t dt = 1) (hi : t (dy i) = 0)
    (α : Word) (hα : none ∈ α)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt (affineClock t d₀ g) z)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x) :
    let R := nativeRhs q ∘ affineClock t d₀ g
    let W := nativeSide q i ∘ affineClock t d₀ g
    let a := fun z => t z * D (dy i) g z
    let β := α.erase none
    jet α W x = g x • jet β (step (sideIndex i) R) x - a x • jet α R x +
      (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun z => -a z) β (step none R) x) := by
  apply clockMixed_word _ _ _ _ _ α hα hg ha hR hW
  have nearby₂ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Point → F} (hf : ContDiffAt ℝ ∞ f x) :
      ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z :=
    (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eventually (by simp)
  filter_upwards [hc,hv,eventually_eventually_nhds.mpr h0,
    nearby₂ hg,nearby₂ hP,nearby₂ hW,nearby₂ hR] with z hcz hvz h0z hgz hPz hWz hRz
  have hgg : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y ∧ D dt g y = 0 :=
    ((hgz.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide)).and h0z
  obtain ⟨h₁,h₂⟩ := actual_affine_clock_value_germs q t d₀ g z i ht hi hcz hvz hgg
  exact PressureRows.fixed_clock_mixed hPz
    (hWz.differentiableAt (by decide)) (hRz.differentiableAt (by decide))
    (HasD.eval (hgz.differentiableAt (by decide)) (dy i))
    (actual_clock_slope_D t g z i ht hgz h0z) h₁ h₂

end MHDFourCusp.MHD.PressureWord

namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open scoped ContDiff
open PressureRows (Chart D Axis dy)
open Divergence (dt)

/-- Formula (4) on a genuine pulled pressure chart. Both coefficient hits
and the nonlinear value remainder are included in the displayed E. -/
theorem actual_affine_clock_joint_formula (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (hα : none ∈ α)
    (ht : t dt = 1) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt (affineClock t d₀ g) z)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hs : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (affineClock t d₀ g x)))
      (state q (affineClock t d₀ g x))) :
    let κ := affineClock t d₀ g
    let d := q.data (κ x)
    let c := (symbols q.e).coeff (pack d)
    let h := unpackValue (jet α (state q ∘ κ) x)
    let a := fun (i : Axis) z => t z * D (dy i) g z
    let R := nativeRhs q ∘ κ
    let β := α.erase none
    let H := projectedLower q.e d h + nonlinear α (valueProjection q.e d.V) (state q ∘ κ) x
    let E := fun i => g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
      fixedVMap d.V (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun z => -a i z) β (step none R) x) - a i x • H
    Coupling.imageZ c (explicitJTimeFine c (clockInput (fun i => a i x) (valueColumn h))) =
      c.Z (valueColumn h) - clockD c (fun i => a i x) (c.Z (valueColumn h)) -
      clockρ c (fun i => a i x) • clockT c E +
      clockC c (fun i => a i x) (clockd c E) ∧
    ∀ i, Coupling.imageB c
      (explicitJTimeFine c (clockInput (fun i => a i x) (valueColumn h))) i =
      a i x • (c.P (c.Z (valueColumn h)) - clockT c (c.Y (valueColumn h))) := by
  let κ := affineClock t d₀ g
  let d := q.data (κ x)
  let c := (symbols q.e).coeff (pack d)
  let h := unpackValue (jet α (state q ∘ κ) x)
  let a := fun (i : Axis) z => t z * D (dy i) g z
  let R := nativeRhs q ∘ κ
  let β := α.erase none
  let projV := fixedVMap d.V
  let L := projV (jet α R x)
  let H := projectedLower q.e d h + nonlinear α (valueProjection q.e d.V) (state q ∘ κ) x
  let S := fun i => g x • projV (jet β (step (sideIndex i) R) x) +
    projV (lowerClock g β (step (sideIndex i) R) x +
      lowerClock (fun z => -a i z) β (step none R) x)
  have hvalid : q.Valid (κ x) := hv.self_of_nhds
  have hcont : ContinuousAt κ x := hc.self_of_nhds
  have hV : q.e.ℓ d.V = 0 := hvalid.base.residual
  have hr : ∀ i, c.M (c.Ri i) = c.C i c.R := fun i => (hvalid.slope i).2
  have hw : ∀ i, q.e.ℓ (h.W i) = 0 := by
    intro i
    let M := q.e.ℓ.comp (ContinuousLinearMap.fst ℝ State ℝ)
    have he : (M ∘ (nativeSide q i ∘ κ)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      hcont.eventually ((hvalid.gauge (dy i)).mono fun z hz => hz.trans (PressureRows.label_y i))
    have hjet := (jet_congr he α).self_of_nhds
    have hz : jet α (fun z => M ((nativeSide q i ∘ κ) z)) x = 0 :=
      hjet.trans (jet_zero α)
    calc
      q.e.ℓ (h.W i) = M (sideValueMap i (jet α (state q ∘ κ) x)) := rfl
      _ = M (jet α (nativeSide q i ∘ κ) x) :=
        congrArg (fun z => M z) (native_side_word q κ x α i hs).symm
      _ = jet α (fun z => M ((nativeSide q i ∘ κ) z)) x :=
        (jet_linear (hW i) M α).symm
      _ = 0 := hz
  have hn : α ≠ [] := by
    intro he
    simp [he] at hα
  have hL : L = -c.P (c.Z (valueColumn h)) + clockd c (c.Y (valueColumn h)) + H := by
    change projV (jet α R x) = _
    have hval := projected_native_rhs_word q κ x α hn hs hR hv.self_of_nhds hf
    change projV (jet α R x) = (q.e.frame d).polarizedValueDerivative h +
      nonlinear α (valueProjection q.e d.V) (state q ∘ κ) x at hval
    rw [hval,actual_projected_principal q.e d h hV hw]
    change _ = _ + H
    unfold H
    abel
  have hY : ∀ i, c.Y (valueColumn h) i = S i - a i x • L := by
    intro i
    have hside : projV (jet α (nativeSide q i ∘ κ) x) = c.Y (valueColumn h) i := by
      rw [native_side_word q κ x α i hs]
      rfl
    have ht := actual_affine_clock_mixed_word q t d₀ g x i ht (hi i) α hα hg (ha i) h0 hc hv hP (hW i) hR
    have hp := congrArg (fun p : State × ℝ => projV p) ht
    change projV (jet α (nativeSide q i ∘ κ) x) =
      projV (g x • jet β (step (sideIndex i) R) x - a i x • jet α R x +
        (lowerClock g β (step (sideIndex i) R) x +
          lowerClock (fun z => -a i z) β (step none R) x)) at hp
    simp only [hside,map_add,map_sub,map_smul] at hp
    change _ = S i - a i x • L
    unfold S L
    rw [hp, map_add]
    abel
  exact ⟨projected_sources_to_joint c (fun i => a i x) (valueColumn h) S H L hV hw hr hL hY,
    (clockRaw_images c (fun i => a i x) (valueColumn h) hV hw hr).2⟩
end MHDFourCusp.MHD.PressureWord.Recovery.Product
