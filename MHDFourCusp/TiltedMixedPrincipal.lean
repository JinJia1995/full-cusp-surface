import MHDFourCusp.TiltedClockWord
import MHDFourCusp.TiltedClockAssembly

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)

def valueColumn (h : PressureRows.Data) : TimeData := ⟨h.J,h.K,h.V,h.W⟩

def projectedLower (e : Eigen) (d h : PressureRows.Data) : State :=
  let q := e.frame d
  (-q.fixedProject (q.low h.U) - q.σ • q.R' h -
    (q.J * q.σ) • h.V - q.ΛU h.U • q.V)

theorem actual_projected_principal (e : Eigen) (d h : PressureRows.Data)
    (hV : e.ℓ d.V = 0) (hW : ∀ i, e.ℓ (h.W i) = 0) :
    let c := (symbols e).coeff (pack d)
    let H := valueColumn h
    (e.frame d).polarizedValueDerivative h =
      -c.P (c.Z H) + clockd c (c.Y H) + projectedLower e d h := by
  let q := e.frame d
  let c := (symbols e).coeff (pack d)
  let H := valueColumn h
  let Y := c.Y H
  let Z := c.Z H
  have hy : ∀ i, c.ℓ (Y i) = 0 := by
    intro i
    change e.ℓ (h.W i - h.K i • d.V) = 0
    rw [map_sub,map_smul,hV,hW,smul_zero,sub_self]
  have hd : c.P (clockd c Y) = clockd c Y := by
    rw [clockd,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,c.P_fixed (Y i) (hy i)]
  have hz : c.M h.V + q.div h.W - q.drift h.K q.V = Z - clockd c Y := by
    have hY : ∀ i, c.D i (Y i) = c.D i (h.W i) - h.K i • c.D i d.V := by
      intro i
      change c.D i (h.W i - h.K i • d.V) = _
      rw [map_sub,map_smul]
    change c.M h.V + (∑ i, c.D i (h.W i)) - (∑ i, h.K i • c.D i d.V) =
      c.M h.V + (∑ i, c.C i (Y i)) - clockd c Y
    simp only [Column.Coeff.C_apply,hY,clockd,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  change q.polarizedValueDerivative h = -c.P Z + clockd c Y + projectedLower e d h
  rw [q.polarized_slope_cancellation h hV]
  change -c.P (c.M h.V + q.div h.W - q.drift h.K q.V + q.low h.U) -
    q.σ • q.R' h - (q.J * q.σ) • h.V - q.ΛU h.U • q.V =
    -c.P Z + clockd c Y + projectedLower e d h
  rw [hz,map_add,map_sub,hd]
  change _ = -c.P Z + clockd c Y +
    (-c.P (q.low h.U) - q.σ • q.R' h - (q.J * q.σ) • h.V - q.ΛU h.U • q.V)
  abel

/-- Assemble the clock commutator and the lower value term without
hiding a mixed identity in the definition of the remainder. -/
theorem projected_sources_to_joint (c : TimeCoeff) (a : Fin 2 → ℝ)
    (h : TimeData) (S : Fin 2 → State) (H L : State)
    (hV : c.ℓ c.V = 0) (hW : ∀ i, c.ℓ (h.w i) = 0)
    (hr : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (hv : L = -c.P (c.Z h) + clockd c (c.Y h) + H)
    (hy : ∀ i, c.Y h i = S i - a i • L) :
    let E := fun i => S i - a i • H
    Cusp.Coupling.imageZ c (explicitJTimeFine c (clockInput a h)) =
      c.Z h - clockD c a (c.Z h) - clockρ c a • clockT c E +
      clockC c a (clockd c E) := by
  let E := fun i => S i - a i • H
  apply clockRaw_joint_formula c a h hV hW hr E
  intro i
  rw [hy i,hv]
  change S i - a i • (-c.P (c.Z h) + clockd c (c.Y h) + H) =
    (S i - a i • H) + a i • (c.P (c.Z h) - clockd c (c.Y h))
  module


open Filter Topology
open scoped ContDiff
open PressureRows (Chart D Axis dy clockChange)
open Divergence (dt)

def fixedVMap (V : State) : (State × ℝ) →L[ℝ] State :=
  ContinuousLinearMap.fst ℝ State ℝ - (ContinuousLinearMap.snd ℝ State ℝ).smulRight V

def sideValueMap (i : Axis) : Q →L[ℝ] (State × ℝ) :=
  ((ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ State _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).prod
  ((ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

theorem native_side_word (q : Chart) (κ : Point → Point) (x : Point) (α : Word)
    (i : Axis) (hc : ContDiffAt ℝ ∞ (state q ∘ κ) x) :
    jet α (nativeSide q i ∘ κ) x = sideValueMap i (jet α (state q ∘ κ) x) :=
  jet_linear hc (sideValueMap i) α

theorem projected_native_rhs_word (q : Chart) (κ : Point → Point) (x : Point)
    (α : Word) (hα : α ≠ [])
    (hs : ContDiffAt ℝ ∞ (state q ∘ κ) x)
    (hr : ContDiffAt ℝ ∞ (nativeRhs q ∘ κ) x)
    (hv : q.Valid (κ x))
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (κ x))) (state q (κ x))) :
    let d := q.data (κ x)
    let h := unpackValue (jet α (state q ∘ κ) x)
    fixedVMap d.V (jet α (nativeRhs q ∘ κ) x) =
      (q.e.frame d).polarizedValueDerivative h +
      nonlinear α (valueProjection q.e d.V) (state q ∘ κ) x := by
  dsimp only
  exact (jet_linear hr (fixedVMap (q.V (κ x))) α).symm.trans
    (projectedValue_word q.e (q.data (κ x)) _ x hs hv.eigen hv.ambient rfl hf α hα)
/-- Formula (4) on a genuine pulled pressure chart. Both coefficient hits
and the nonlinear value remainder are included in the displayed E. -/
theorem actual_clock_joint_formula (q : Chart) (t : Point →L[ℝ] ℝ)
    (g : Point → ℝ) (x : Point) (α : Word) (hα : none ∈ α)
    (ht : t dt = 1) (hi : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt (clockChange t dt g) z)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (clockChange t dt g z))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ clockChange t dt g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ clockChange t dt g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ clockChange t dt g) x)
    (hs : ContDiffAt ℝ ∞ (state q ∘ clockChange t dt g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (clockChange t dt g x)))
      (state q (clockChange t dt g x))) :
    let κ := clockChange t dt g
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
  let κ := clockChange t dt g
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
    have ht := actual_clockMixed_word q t g x i ht (hi i) α hα hg (ha i) h0 hc hv hP (hW i) hR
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
