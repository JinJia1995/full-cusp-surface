import TerminalPrefixSpatial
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

/-- Pointwise bound for a single mixed graph jet coming directly from the
unweighted energy envelope on an actual regular slice. -/
theorem terminalPrefixJet_bounded (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (p : Ico t₀ (min T Tmax)) (low : (g p).low (n+1) ψ p ≤ δ)
    (j : ℕ) (hj : j < 7*sob (n+1)) {B : ℝ}
    (hB : ∀ z, ‖mixed e (List.replicate j a) (join r ψ) (ax.point p z)‖ ≤ B) :
    ∀ z, ‖terminalPrefixJet (g:=g) j p z‖ ≤ δ+B := by
  intro z
  letI := ax.nonempty
  let H := join (g p).q (g p).φ
  let W := join ((g p).q-r) ((g p).φ-ψ)
  let ref := join r ψ
  let w := List.replicate j a
  have hs : ContDiff ℝ ∞ H := join_smooth ((g p).initial z).graph ((g p).initial z).position
  have hr' : ContDiff ℝ ∞ ref := join_smooth hr hψ
  have hw : ContDiff ℝ ∞ W := join_smooth (((g p).initial z).graph.sub hr)
    (((g p).initial z).position.sub hψ)
  have hj' : w.length < 7*sob (n+1) := by simpa [w] using hj
  have bw := (envelope_le (n+1) e hw ax.continuous).mp low w hj' z
  have he : mixed e w H (ax.point p z) =
      mixed e w W (ax.point p z) + mixed e w ref (ax.point p z) := by
    have eq : W = H-ref := rfl
    rw [eq,mixed_sub e _ hs hr']
    simp only [Pi.sub_apply, sub_add_cancel]
  simp only [terminalPrefixJet,dif_pos p.property]
  change ‖mixed e w H (ax.point p z)‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add bw (hB z))

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Uniform bound on any fixed rectangular component of the reference. -/
theorem reference_graph_value_bound (j : ℕ) (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (s₀ s₁ : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc s₀ s₁, ∀ z : Icc lo up,
      ‖mixed e (List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B := by
  let F := fun p : ℝ × Icc lo up =>
    mixed e (List.replicate j a) (join r ψ) (ax.point p.1 p.2)
  have hc : Continuous F := (Composition.smooth e _ (join_smooth hr hψ)).continuous.comp ax.continuous
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Icc lo up)))).exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn F (Icc s₀ s₁ ×ˢ univ))
  exact ⟨B,fun s hs z => hB (s,z) ⟨hs,mem_univ _⟩⟩

variable [CompleteSpace E]

/-- Closed representative of a terminal graph jet. The endpoint is a
proven limit, and the same bounds hold there without any regularity
assumption on the physical trace. -/
theorem Realizes.closed_terminalPrefixJet (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) {field : D → E}
    (actual : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → (g v).U =ᶠ[𝓝 x] field)
    (hT : t₀ < T) (late : T < Tmax) (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (low : ∀ p : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (p : ℝ), (g p).low (n+1) ψ s ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) {Bt Bx B₀ : ℝ}
    (hBt : ∀ s ∈ Icc t₀ (min T Tmax), ∀ z,
      ‖mixed e (t::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ Bt)
    (hBx : ∀ s ∈ Icc t₀ (min T Tmax), ∀ i z,
      ‖mixed e (i::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ Bx)
    (hB₀ : ∀ s ∈ Icc t₀ (min T Tmax), ∀ z,
      ‖mixed e (List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B₀) :
    ∃ F : ℝ → Icc lo up → Q ι E × ℝ,
      (∀ s ∈ Ico t₀ T, F s = terminalPrefixJet (g:=g) j s) ∧
      (∀ s ∈ Icc t₀ T, ∀ z, ‖F s z‖ ≤ δ+B₀) ∧
      (∀ u ∈ Icc t₀ T, ∀ v ∈ Icc t₀ T, ∀ z, ‖F v z - F u z‖ ≤ (δ+Bt)*|v-u|) ∧
      (∀ s ∈ Icc t₀ T, ∀ z z', ‖F s z' - F s z‖ ≤ (n+1:ℝ)*(δ+Bx)*‖z'.val-z.val‖) := by
  classical
  obtain ⟨P,_hPc,hP,rate⟩ := Realizes.terminalPrefixJet_limit ok same actual hT late hr hψ low j hj hBt
  let F : ℝ → Icc lo up → Q ι E × ℝ :=
    fun s => if s<T then terminalPrefixJet (g:=g) j s else P
  have eq (s) (hs : s ∈ Ico t₀ T) : F s = terminalPrefixJet (g:=g) j s := if_pos hs.2
  have ep : F T = P := if_neg (lt_irrefl _)
  have bound (s : ℝ) (hs : s ∈ Ico t₀ T) (z : Icc lo up) : ‖F s z‖ ≤ δ+B₀ := by
    let p : Ico t₀ (min T Tmax) := ⟨s,hs.1,lt_min hs.2 (hs.2.trans late)⟩
    rw [eq s hs]
    exact terminalPrefixJet_bounded hr hψ p (low p p ⟨hs.1,le_rfl⟩) j (Nat.lt_of_succ_lt hj)
      (hB₀ p ⟨hs.1,p.property.2.le⟩) z
  have space (s : ℝ) (hs : s ∈ Ico t₀ T) (z z' : Icc lo up) :
      ‖F s z' - F s z‖ ≤ (n+1:ℝ)*(δ+Bx)*‖z'.val-z.val‖ := by
    let p : Ico t₀ (min T Tmax) := ⟨s,hs.1,lt_min hs.2 (hs.2.trans late)⟩
    rw [eq s hs]
    exact terminalPrefixJet_space_modulus hr hψ p (low p p ⟨hs.1,le_rfl⟩) j hj
      (hBx p ⟨hs.1,p.property.2.le⟩) z z'
  have epbound (z) : ‖P z‖ ≤ δ+B₀ := by
    apply le_of_tendsto (hP.tendsto_at z).norm
    filter_upwards [Ico_mem_nhdsLT hT] with s hs
    rw [← eq s hs]
    exact bound s hs z
  have epspace (z z') : ‖P z' - P z‖ ≤ (n+1:ℝ)*(δ+Bx)*‖z'.val-z.val‖ := by
    apply le_of_tendsto ((hP.tendsto_at z').sub (hP.tendsto_at z)).norm
    filter_upwards [Ico_mem_nhdsLT hT] with s hs
    rw [← eq s hs]
    exact space s hs z z'
  have forward (u) (hu : u ∈ Icc t₀ T) (v) (hv : v ∈ Icc t₀ T) (huv : u ≤ v) (z) :
      ‖F v z-F u z‖ ≤ (δ+Bt)*(v-u) := by
    rcases hv.2.eq_or_lt with h_eq | h_lt
    · subst v
      rcases hu.2.eq_or_lt with h_eq | h_lt
      · simp [h_eq]
      · rw [ep,eq u ⟨hu.1,h_lt⟩]
        exact rate u ⟨hu.1,h_lt⟩ z
    · rw [eq v ⟨hv.1,h_lt⟩,eq u ⟨hu.1,huv.trans_lt h_lt⟩]
      exact Realizes.terminalPrefixJet_time_modulus ok same actual hr hψ low j hj hBt
        ⟨hv.1,lt_min h_lt (h_lt.trans late)⟩ ⟨hu.1,huv⟩ z
  refine ⟨F,eq,?_,?_,?_⟩
  · intro s hs z
    rcases hs.2.eq_or_lt with heq|hlt
    · rw [heq,ep]
      exact epbound z
    · exact bound s ⟨hs.1,hlt⟩ z
  · intro u hu v hv z
    rcases le_total u v with huv|hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      exact forward u hu v hv huv z
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact forward v hv u hu hvu z
  · intro s hs z z'
    rcases hs.2.eq_or_lt with heq|hlt
    · rw [heq,ep]
      exact epspace z z'
    · exact space s ⟨hs.1,hlt⟩ z z'

section SmoothResult

variable
    {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
    {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
    {win : ShapeWindow ref} {N : ℕ} {field : D → E} {τ ξ ρ : ℝ}

/-- Preserve actual smooth graph witnesses and closed jets from the
already-verified smooth theorem. All constants on the right use only the
reference profiles and the existing uniform low-order envelope. -/
theorem SmoothResult.closed_graph_jets (res : SmoothResult ax win S A N field τ T ξ ρ)
    (wave : Datum b A f w x₀) (hs : 0 < Plane.T w x₀ - τ) (ht : Plane.T w x₀ - τ < T) :
    let s := Plane.T w x₀-τ
    let bmax := Plane.T w x₀+τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let I := Ico s (min T bmax)
    ∃ (g : I → GraphInterval e t a y b S ax.point r l A (f x₀) ax.period s bmax),
      (∀ p : I, ∀ u ∈ Icc s (p : ℝ), ∀ z,
        (g p).q (ax.point u z) = recover a y b
          (physicalJet e field (ax.labelLine u z ((g p).φ (ax.point u z))))) ∧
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
  obtain ⟨_,_,_,h,g,J,align,same,ok,_,low,late,_⟩ := res
  have actual (p : I) (x : D) (hx : θ x ∈ Icc s (p : ℝ)) : (g p).U =ᶠ[𝓝 x] field := by
    rw [(ok p).physical,(align p).1]
    exact prefixField_germ θ (e t) s (min T bmax) field p hs hx
  refine ⟨g,?_,?_⟩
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

#print axioms Cusp.StripNorm.terminalPrefixJet_bounded
#print axioms Cusp.StripNorm.reference_graph_value_bound
#print axioms Cusp.StripNorm.Realizes.closed_terminalPrefixJet
#print axioms Cusp.StripNorm.SmoothResult.closed_graph_jets
