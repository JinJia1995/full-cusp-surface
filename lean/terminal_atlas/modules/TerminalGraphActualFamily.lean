import TerminalSmoothJets
import FieldLabels
import SmoothResult

open Set Filter
open scoped Topology ContDiff

namespace Cusp.StripNorm
open Frame Chain Weights SimpleWave Strip FromGraph

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax R : ℝ} {n : ℕ} {lo up : Point n} {ax : Axes e t a y θ l lo up R}
  {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
  {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
  {ψ : D → ℝ} {δ : ℝ}

section SmoothResult

variable
    {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
    {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
    {win : ShapeWindow ref} {N : ℕ} {field : D → E} {τ ξ ρ : ℝ}

/-- Preserve actual smooth graph witnesses and closed jets from the
already-verified smooth theorem. All constants on the right use only the
reference profiles and the existing uniform low-order envelope. -/
theorem SmoothResult.closed_graph_jets_actual [FiniteDimensional ℝ E] (res : SmoothResult ax win S A N field τ T ξ ρ)
    (wave : Datum b A f w x₀) (hs : 0 < Plane.T w x₀ - τ) (ht : Plane.T w x₀ - τ < T) :
    let s := Plane.T w x₀-τ
    let bmax := Plane.T w x₀+τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let I := Ico s (min T bmax)
    ∃ (g : I → GraphInterval e t a y b S ax.point r l A (f x₀) ax.period s bmax),
      (∀ p : I, (p:ℝ) ≤ (g p).stop ∧ (g p).low (n+1) ψ p ≤ ξ*(ref.c/100)) ∧
      (∀ p : I, ref.c*(T-(p:ℝ)) ≤ leastSpacing (graphJ (g p).q ax.point) p) ∧
      (∀ p : I, ∀ z, (g p).q (ax.point p z) ∈ K) ∧
      (∀ p : I, ∀ z, graphJ (g p).q ax.point p z =
        (b.ℓ (directional e a field (ax.labelLine p z ((g p).φ (ax.point p z)))))⁻¹) ∧
      (∀ p : I, ∀ z, graphJ (g p).q ax.point p z > 0) ∧
      (∃ J₀ : Icc lo up → ℝ, Continuous J₀ ∧ (∀ z, 0 ≤ J₀ z) ∧ (∃ z, J₀ z = 0) ∧
        TendstoUniformly (fun p : I => graphJ (g p).q ax.point p) J₀ atTop) ∧
      (∀ p : I, ∀ u ∈ Icc s (p : ℝ), ∀ z,
        (g p).q (ax.point u z) = recover a y b
          (physicalJet e field (ax.labelLine u z ((g p).φ (ax.point u z))))) ∧
      (∀ p : I, ∀ u ∈ Icc s (p : ℝ), ∀ z,
        |(g p).φ (ax.point u z) - ψ (ax.point u z)| ≤ ξ*(ref.c/100)) ∧
      ∀ j : ℕ, j+1 < 7*sob (n+1) → ∀ Bt Bx B₀ : ℝ,
      (∀ u ∈ Icc s bmax, ∀ z, ‖mixed e (t::List.replicate j a) (join r ψ) (ax.point u z)‖ ≤ Bt) →
      (∀ u ∈ Icc s bmax, ∀ i z, ‖mixed e (i::List.replicate j a) (join r ψ) (ax.point u z)‖ ≤ Bx) →
      (∀ u ∈ Icc s bmax, ∀ z, ‖mixed e (List.replicate j a) (join r ψ) (ax.point u z)‖ ≤ B₀) →
      ∃ F : ℝ → Icc lo up → Q ι E × ℝ,
        (∀ u ∈ Ico s T, F u = terminalPrefixJet (g:=g) j u) ∧
        (∀ u ∈ Icc s T, ∀ z, ‖F u z‖ ≤ ξ*(ref.c/100)+B₀) ∧
        (∀ u ∈ Icc s T, ∀ v ∈ Icc s T, ∀ z, ‖F v z - F u z‖ ≤ (ξ*(ref.c/100)+Bt)*|v-u|) ∧
        (∀ u ∈ Icc s T, ∀ z z', ‖F u z' - F u z‖ ≤ (n+1:ℝ)*(ξ*(ref.c/100)+Bx)*‖z'.val-z.val‖) := by
  intro s bmax r ψ I
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨roots,_,_,h,g,J,align,same,ok,labels,low,late,_,G,P,hG,jlim,hn,_,_,_,_,_,_,_,_,z₀,hz₀,_,_,gap⟩ := res
  have actual (p : I) (x : D) (hx : θ x ∈ Icc s (p : ℝ)) : (g p).U =ᶠ[𝓝 x] field := by
    rw [(ok p).physical,(align p).1]
    exact prefixField_germ θ (e t) s (min T bmax) field p hs hx
  have jEq (p : I) : graphJ (g p).q ax.point p = J p := (low p p ⟨p.prop.1,le_rfl⟩).1
  have jPos (p : I) (z : Icc lo up) : 0 < graphJ (g p).q ax.point p z :=
    ((g p).eqn p ⟨p.prop.1,(ok p).stop.ge⟩ z).positive
  refine ⟨g,fun p => ⟨(ok p).stop.ge,(low p p ⟨p.prop.1,le_rfl⟩).2.2⟩,?_,?_,?_,jPos,?_,?_,?_,?_⟩
  · intro p
    rw [show leastSpacing (graphJ (g p).q ax.point) p = leastSpacing J p by
      unfold leastSpacing; rw [jEq p]]
    exact (gap p ⟨p.prop.1,p.prop.2.trans_le (min_le_left _ _)⟩).1
  · intro p z
    let x := ax.labelLine p z ((g p).φ (ax.point p z))
    have hx : θ x = (p:ℝ) := (ax.labelLine_coord p z ((g p).φ (ax.point p z))).1
    have hgerm := actual p x (hx.symm ▸ (show (p:ℝ) ∈ Icc s (p:ℝ) from ⟨p.prop.1,le_rfl⟩))
    have sm : ContDiff ℝ ∞ (g p).U := (ok p).physical.symm ▸ (h p).bracket.smooth
    have atP := (g p).eqn p ⟨p.prop.1,(ok p).stop.ge⟩ z
    have eq := (atP.chart.entry_recover atP.position sm).eq_of_nhds
    have hjet : physicalJet e (g p).U x = physicalJet e field x :=
      Prod.ext hgerm.eq_of_nhds (funext fun j => (Germ.mixed_eventuallyEq e [j] hgerm).eq_of_nhds)
    obtain ⟨root,rate⟩ := labels p p ⟨p.prop.1,le_rfl⟩ z
    have jp := jPos p z
    rw [jEq p] at jp
    have pSlope : 0 < branchSlope e a l b field (ax.point p z) ((g p).φ (ax.point p z)) :=
      inv_pos.mp (jp.trans_eq rate)
    rw [eq]
    change recover a y b (physicalJet e (g p).U x) ∈ K
    rw [hjet]
    exact interior_subset (roots p p ⟨p.prop.1,le_rfl⟩ z _ root pSlope)
  · intro p z
    exact (congrFun (jEq p) z).trans (labels p p ⟨p.prop.1,le_rfl⟩ z).2
  · refine ⟨G,hG,hn,⟨z₀,hz₀⟩,?_⟩
    have toward := contact_approach ht late
    rw [Metric.tendstoUniformly_iff] at jlim ⊢
    intro ε hε
    filter_upwards [toward.eventually (jlim ε hε)] with p hp z
    rw [jEq p]
    exact hp z
  · intro p u hu z
    let q := ax.point u z
    let x := ax.labelLine u z ((g p).φ q)
    have hx : θ x = u := (ax.labelLine_coord u z ((g p).φ q)).1
    have hgerm := actual p x (hx.symm ▸ hu)
    have sm : ContDiff ℝ ∞ (g p).U := (ok p).physical.symm ▸ (h p).bracket.smooth
    have atP := (g p).eqn u ⟨hu.1,hu.2.trans (ok p).stop.ge⟩ z
    have eq := (atP.chart.entry_recover atP.position sm).eq_of_nhds
    have hjet : physicalJet e (g p).U x = physicalJet e field x :=
      Prod.ext hgerm.eq_of_nhds (funext fun j => (Germ.mixed_eventuallyEq e [j] hgerm).eq_of_nhds)
    exact eq.trans (congrArg (recover a y b) hjet)
  · intro p u hu z
    have hψ : ContDiff ℝ ∞ ψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
    exact (GraphInterval.position_low ax (g p) hψ (s := u) (low p u hu).2.2 z).1
  · intro j hj Bt Bx B₀ ht' hx' h0' 
    have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ (wave.smooth.comp ref.smooth) ref.smooth
      (wave.speed.comp ref.smooth)
    have hψ : ContDiff ℝ ∞ ψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
    exact Realizes.closed_terminalPrefixJet ok same actual ht late hr hψ (fun p u hu => (low p u hu).2.2)
      j hj (fun u hu => ht' u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩)
      (fun u hu => hx' u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩)
      (fun u hu => h0' u ⟨hu.1,hu.2.trans (min_le_right _ _)⟩)

end SmoothResult

end Cusp.StripNorm


#print axioms Cusp.StripNorm.SmoothResult.closed_graph_jets_actual
