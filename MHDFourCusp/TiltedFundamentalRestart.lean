import MHDFourCusp.TiltedCutTracePeriod

/-! A single transverse period of genuine, bounded cut traces suffices
for the all-direction restart. The longitudinal extension is made by
the cutoff already used in the native restart, not by periodicity. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain FullShear FullBoundary Set Filter
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

/-- Geometry alone; old-domain coverage is not an input to this record. -/
structure LocalCutShape {I : Type} (R T : I → Space → ℝ) (c a d : ℝ) : Prop where
  cutSmooth : ∀ i, ContDiff ℝ ∞ (R i)
  roofSmooth : ∀ i, ContDiff ℝ ∞ (T i)
  cutPeriodic : ∀ i, HeightPeriods (R i)
  roofPeriodic : ∀ i, HeightPeriods (T i)
  cutSlope : ∀ i x, slopeSize (grad (R i) x) ≤ 9/16
  roofSlope : ∀ i x, slopeSize (grad (T i) x) ≤ 9/16
  cutPositive : ∀ i x, 0 < R i x
  roofGap : ∀ i x, 0 ≤ T i x-R i x ∧ T i x-R i x ≤ d
  flatCut : ∀ i, ∃ a₀ : ℝ, ∀ x, a < |x 0-c| → R i =ᶠ[𝓝 x] fun _ => a₀
  raisedSupport : ∀ i x, R i x < T i x → |x 0-c| ≤ a

theorem fundamental_cut_attach_budget {I : Type} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum))
    (c a b ρ H C d : ℝ) (ha : 0 < a) (hab : a < b) (hρ : 0 ≤ ρ)
    (hSafe : StrictTraceBall ρ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (R T : I → Space → ℝ) (geom : LocalCutShape R T c a d)
    (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
      ‖mixed es α (R i) x‖ ≤ H)
    (hCell : ∀ i (X : ℝ) (y : FullAtlas.Y 2), |X-c| ≤ b →
      (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let x := normalPoint X y
      graphEvent (R i) x ∈ u.dom ∧ u.sol (graphEvent (R i) x) ∈ Metric.closedBall rest ρ ∧
      CutTraceBound u.sol (R i) C x) :
    ∃ E ≥ (0:ℝ), ∃ g : I → Datum,
      (∀ i, AttachDatum datum u (Metric.closedBall rest ρ) E d (R i) (T i) (g i)) ∧
      ∀ i x, |x 0-c| ≤ a → g i x = u.sol (graphEvent (R i) x) := by
  let raw := fun i : I => cutTrace u.sol (R i)
  have hw (i : I) (x : Space) (hx : |x 0-c| ≤ b) :
      graphEvent (R i) x ∈ u.dom ∧ u.sol (graphEvent (R i) x) ∈ Metric.closedBall rest ρ ∧
      CutTraceBound u.sol (R i) C x := by
    have he : normalPoint (x 0) (fun j => x j.succ) = x := by
      funext j
      cases j using Fin.cases <;> rfl
    have hh := tilted_cut_trace_periodic u (geom.cutSmooth i).continuous
      (geom.cutPeriodic i) (geom.cutPositive i) ρ C (x 0) (fun y hy => hCell i (x 0) y hx hy)
      (fun j => x j.succ)
    rwa [he] at hh
  have hper (i : I) (j : Fin 2) (x : Space) (hx : |x 0-c| ≤ b) :
      raw i (x+(2*Real.pi) • es j.succ) = raw i x :=
    (graphEvent_nhds_shift u (geom.cutSmooth i).continuous (geom.cutPeriodic i)
      x (hw i x hx).1 (geom.cutPositive i x) j).self_of_nhds
  have hg (i : I) (x : Space) (hx : a < |x 0-c|) : grad (R i) x = 0 := by
    obtain ⟨a₀,h⟩ := geom.flatCut i
    funext j
    unfold grad
    rw [(h x hx).fderiv_eq,fderiv_const]
    rfl
  let P := C+‖rest‖
  let A := ‖((Aug.coords (E := State) (W := SlopeState)).symm.toContinuousLinearMap)‖ *
    max P (‖embedSlope‖*H)
  have hP : 0 ≤ P := add_nonneg hC (norm_nonneg _)
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (hP.trans (le_max_left _ _))
  have hs (i : I) (x : Space) (hx : |x 0-c| ≤ b) :
      ContDiffAt ℝ ∞ (fun y => profile (R i) (raw i) y - (Aug.pair rest 0 : Aux)) x := by
    have hb : ContDiffAt ℝ ∞ (raw i) x := (hw i x hx).2.2.1
    have hf : ContDiffAt ℝ ∞ (profile (R i) (raw i)) x :=
      (Aug.coords (E := State) (W := SlopeState)).symm.contDiff.contDiffAt.comp x
        (hb.prodMk (embedSlope.contDiff.contDiffAt.comp x (grad_smooth (geom.cutSmooth i)).contDiffAt))
    exact hf.sub contDiffAt_const
  have hraw (i : I) (x : Space) (hx : |x 0-c| ≤ b) (α : List (Fin 3)) (hα : α.length ≤ 6) :
      ‖mixed es α (fun y => raw i y-rest) x‖ ≤ P := by
    have ⟨hf,hf'⟩ := (hw i x hx).2.2
    change ContDiffAt ℝ ∞ (raw i) x at hf
    change ‖mixed es α (raw i + fun _ => -rest) x‖ ≤ _
    rw [Reg.mixed_add_local es α hf contDiffAt_const]
    have hc : ‖mixed es α (fun _ : Space => -rest) x‖ ≤ ‖rest‖ := by
      cases α with
      | nil => change ‖-rest‖ ≤ ‖rest‖; simp
      | cons j β =>
        rw [mixed_cons]
        have hz : Chain.directional es j (fun _ : Space => -rest) = 0 := by
          funext y; simp [Chain.directional]
        rw [hz,Reg.mixed_zero]
        simpa using norm_nonneg rest
    exact (norm_add_le _ _).trans (add_le_add (hf' α hα) hc)
  obtain ⟨E,hE,g,hDat⟩ := uniform_localized_trace_budget c a b ρ A ha hab hρ hA R raw
    geom.cutSmooth hg geom.cutSlope hs (fun i x hx α hα =>
      augmented_trace_word_le (geom.cutSmooth i).contDiffAt (hw i x hx).2.2.1 P H
        hP hH (hraw i x hx) (fun β h₀ hb => heightWords i x β h₀ (hb.trans (by decide))) α hα)
    (fun i x hx => (hw i x hx).2.1) hper
  refine ⟨E,hE,g,?_,fun i => (hDat i).2.2.1⟩
  intro i
  obtain ⟨hgs,hgp,hTrace,hBound⟩ := hDat i
  exact covered_attach_datum u hab.le hSafe (geom.cutSmooth i) (geom.roofSmooth i)
    (geom.cutPeriodic i) (geom.roofPeriodic i) hgs hgp hBound (geom.cutPositive i)
    (geom.cutSlope i) (geom.roofSlope i) (geom.roofGap i) (geom.flatCut i)
    (geom.raisedSupport i) (fun x hx => (hw i x hx).1) (fun x hx => (hw i x hx).2.1) hTrace

/-- A bounded fundamental cut gives one positive restart time for
all cuts in the family, with brackets read from the old solution. -/
theorem fundamental_old_pressure_restart :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (c a b d H C₀ δ γ C : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
      (ell : State →L[ℝ] ℝ) (R T : I → Space → ℝ) (geom : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖mixed es α (R i) x‖ ≤ H)
      (hCell : ∀ i (X : ℝ) (y : FullAtlas.Y 2), |X-c| ≤ b →
        (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
        let x := normalPoint X y
        graphEvent (R i) x ∈ u.dom ∧ u.sol (graphEvent (R i) x) ∈ Metric.closedBall rest ρ ∧
        CutTraceBound u.sol (R i) C₀ x),
      ∃ σ > 0, ∀ (i : I) (a₀ s₀ k : ℝ) (y : Space) (l r A B : ℝ),
        0 < k → k ≤ C →
        OldRestartBracket u.sol (R i) (T i) ell a₀ s₀ k y l r A B d δ γ →
        ∀ h ∈ Ioc 0 σ,
        let p := fun x => event (a₀+(s₀+h)*k) (pressureLine y x)
        let P := pressureOnLine u.sol ell (a₀+(s₀+h)*k) y
        (∀ x ∈ Icc l r, p x ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (p x)) ∧
        (∀ x ∈ Ioo l r, γ/2 ≤ deriv P x) ∧
        ∀ v ∈ Icc A B, ∃! x, x ∈ Ioo l r ∧ P x = v := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := uniform_attached_pressure_roots
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I datum u hu c a b d H C₀ δ γ C ha hab hd hH hC₀ hδ hγ hC ell R T geom heightWords hCell
  obtain ⟨E,hE,g,hDat,_⟩ := fundamental_cut_attach_budget u c a b ρ H C₀ d ha hab hρ.le hBall
    hH hC₀ R T geom heightWords hCell
  obtain ⟨σ,hσ,hStep⟩ := restart u hu E d δ γ C hE hd hδ hγ hC ell R T g hDat
  refine ⟨σ,hσ,?_⟩
  intro i a₀ s₀ k y l r A B hk hkC h
  have hline : Differentiable ℝ (pressureLine y) :=
    (differentiable_const (c := y)).add (differentiable_id.smul_const _)
  have same := attach_datum_old_pressure u (hDat i) ell (pressureLine y)
    (a₀+s₀*k) l r hd h.width hline h.flat
  have hL : ell (g i (pressureLine y l)) ≤ A-δ :=
    ((same.1 (left_mem_Icc.mpr h.width.le)).le).trans h.leftRoom
  have hR : B+δ ≤ ell (g i (pressureLine y r)) :=
    h.rightRoom.trans ((same.1 (right_mem_Icc.mpr h.width.le)).ge)
  have hD (x : ℝ) (hx : x ∈ Icc l r) :
      γ ≤ deriv (fun x => ell (g i (pressureLine y x))) x :=
    (h.slope x hx).trans (same.2 hx).ge
  exact hStep i a₀ s₀ k y l r A B h.width hk hkC h.flat hL hR hD

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.fundamental_cut_attach_budget

#print axioms MHDFourCusp.MHD.GraphVector.fundamental_old_pressure_restart
