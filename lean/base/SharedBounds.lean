import CoreWindow
import UniformPair
import VolumeUniform

/-!
# Common bounds on an arbitrary family of regular intervals

Each index may have its own solution, minimum spacing and right endpoint.
The reference and the ambient chart are fixed up to Tmax. The family of
regular intervals carries no topology. In particular its minimum spacing
need not have a positive lower bound.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {r : D → Q ι E} {ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ : ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius j P CD B₀ : ℝ}
variable {D₀ width : ℝ}


omit [Nonempty Ω] in
/-- Choose the recovery constant before the actual graph and the right
endpoint of its regular time interval. The coefficient comparison is
the only input to this choice. -/
theorem UniformTest.shared_input (u : UniformTest b S K M H) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {q : D → Q ι E} {φ : D → ℝ} {U : D → E} {t₁ : ℝ},
      Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H →
      ∀ τ ∈ Icc t₀ t₁,
      (∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) →
      ∀ center : Set Ω, MeasurableSet center →
        (∫ z, center.indicator (coreInput d N (μ τ) e t q r (X τ)) z ∂m) ≤
          B₁ * ((∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) +
            (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2) := by
  obtain ⟨L,hL,hr⟩ := u.core_recovery (κ := κ) (D := D)
  refine ⟨L,hL,?_⟩
  intro μ J q φ U t₁ w τ ht h center hc
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have iu := (Spatial.integrable_slice m (w.input_cont ht)).indicator hc
  have iz : Integrable (coreZY center d N (μ τ) e t b q r S (X τ)) m := by
    have iv (α : List κ) : Integrable (fun z => zyField e b q r S α (X τ z)) m :=
      Spatial.integrable_slice m (centralSquare_continuous e α hx w.graph w.ref
        (fun z => (h z).regular) (fun z => (w.metric _ (w.here τ ht z)).continuousAt))
    exact (Orders.int_combine m (lowWords κ N) (lowPower d t) (μ τ)
      (f := fun α z => zyField e b q r S α (X τ z)) (fun α _ => iv α)).indicator hc
  rw [mul_add, add_comm, ← sub_le_iff_le_add, ← integral_const_mul,
    ← integral_sub iu (iz.const_mul L)]
  refine w.input_control ht hL (iu.sub (iz.const_mul L)) fun z => ?_
  have hp := (w.slab.jpos τ ht z).le
  have hw (α : List κ) := Real.rpow_nonneg (w.slab.pos τ ht).le (2 * lowPower d t α)
  by_cases hz : z ∈ center
  · rw [indicator_of_mem hz, coreZY, indicator_of_mem hz, sub_le_iff_le_add, add_comm,
      ← mul_add, coreInput]
    unfold Orders.weighted
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← mul_add, mul_left_comm L]
    refine mul_le_mul_of_nonneg_left ?_ (hw α)
    have hu : (q (X τ z)).2.1.1 ≤ 1 := (w.spacing τ ht z).trans_le (w.slab.upper τ ht z)
    exact (hr (h z) (w.here τ ht z) hu α (mixed e α (φ-ψ) (X τ z))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (base_le _ _ hp)) hL)
  · rw [indicator_of_not_mem hz, coreZY, indicator_of_not_mem hz, mul_zero, sub_zero]
    exact mul_nonneg hL (Finset.sum_nonneg fun α _ => mul_nonneg (hw α)
      ((base_nonneg _ _).trans (base_le _ _ hp)))

variable [FiniteDimensional ℝ E] {I : Type*} [Nonempty I]
  {endTime : I → ℝ} {Tmax : ℝ}
  {μ : I → ℝ → ℝ} {J : I → ℝ → Ω → ℝ} {q : I → D → Q ι E} {φ : I → D → ℝ}
  {U : I → D → E}

open Frozen

/- The constants majorize all admissible slices of all the supplied
solutions. The measurable set for the central term is chosen last. -/
set_option maxHeartbeats 6800000 in
theorem shared_estimates
    (w : ∀ i, Window m (μ i) (J i) d N e t a y X (q i) r (φ i) ψ b S η χ l
      (U i) A U₀ B C t₀ (endTime i) K M H)
    (ends : ∀ i, endTime i ≤ Tmax)
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (there : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hp : ∀ i, ∀ τ ∈ Icc t₀ (endTime i), ∀ z,
      AtPoint e t a y b (q i) r (φ i) l (U i) A U₀ S (X τ z))
    (href : ∀ τ ∈ Icc t₀ Tmax, ∀ z, LabelReference e t a b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ Tmax, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hD : 0 ≤ D₀)
    (emb : ∀ i, ∀ s ∈ Icc t₀ (endTime i), ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q i-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q i-r)) (X s u)))
    (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ i, ∀ τ ∈ Icc t₀ (endTime i), ∀ z, J i τ z < j → ∀ k, k ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e k (fun v => (q i v).2.1.1)
        (X τ z + u • e k) (X τ z'))
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ s ∈ Ico t₀ Tmax, ∀ z k, ‖directional e k r (X s z)‖ ≤ B₀) :
    ∃ L₁ Ce Cq A₁ V : ℝ, 1 ≤ L₁ ∧ 0 ≤ Ce ∧ 0 ≤ Cq ∧ 0 ≤ A₁ ∧ 0 ≤ V ∧
    ∀ i, (∀ τ ∈ Icc t₀ (endTime i),
      stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ ≤ 1 → envelope d e (join ((q i)-r) ((φ i)-ψ)) X τ ≤ radius →
      (∀ z, LowerBounds (b.coeff ((q i) (X τ z))) (S ((q i) (X τ z)))
      ((b.coeff ((q i) (X τ z))).D₀ (fun n => deriv (lineSymm e t a y S (q i) (X τ z) n) 0))
      (lineChange e t a y b (q i) (X τ z)) L₁) ∧
      (∀ α : List κ, α.length ≤ N → Integrable (fun z => rawSquare (rowError (b.coeff ((q i) (X τ z))) (lineData e t a y (q i) r α (X τ z)))) m ∧
      Exchange.weight ((μ i) τ) (s₀ d) t α ^ 2 * (∫ z, rawSquare (rowError (b.coeff ((q i) (X τ z))) (lineData e t a y (q i) r α (X τ z))) ∂m) ≤
        Ce * ((μ i) τ) ^ (-(8:ℝ)/5) * (stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ) ^ 2) ∧
      ∀ center : Set Ω, MeasurableSet center →
      (∫ z, coreQ center d N ((μ i) τ) e t a y b (q i) r (X τ) z ∂m) ≤
      Cq * ((∫ z, coreZY center d N ((μ i) τ) e t b (q i) r S (X τ) z ∂m) +
        (μ i) τ ^ (-(3:ℝ)/5) * (stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ)^2)) ∧
    (∀ {c R ε : ℝ} (k : Costs d N c R ε (testedCost M H)),
      ∀ τ ∈ Ico t₀ (endTime i), stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ ≤ 1 →
      envelope d e (join ((q i)-r) ((φ i)-ψ)) X τ ≤ radius →
      ∀ (h : ∀ z, AtPoint e t a y b (q i) r (φ i) l (U i) A U₀ S (X τ z)),
      FluxBudget m d N t ((μ i) τ) ((k.A - A₁) * ((μ i) τ ^ (-(4:ℝ)/5) * (stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ) ^ 2 + ε ^ 2))
        (topJets e t a y b (q i) r (φ i) ψ S χ X τ h (localRows e t a y b (q i) r (X τ))) →
      TopRest m d N t ((μ i) τ) (k.A * ((μ i) τ ^ (-(4:ℝ)/5) * (stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ) ^ 2 + ε ^ 2))
        (topJets e t a y b (q i) r (φ i) ψ S χ X τ h (localRows e t a y b (q i) r (X τ)))) ∧
    (∀ τ ∈ Ico t₀ (endTime i),
      stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ ≤ 1 →
      envelope d e (join ((q i)-r) ((φ i)-ψ)) X τ ≤ radius →
      ∀ α : List κ, α.length ≤ N →
      Integrable (fun z => χ z ^ 2 * (chartRemainder e t a y (q i) r (φ i) ψ b S α (X τ z) +
        chartDivergence e t a y (q i) r b S α (X τ z))) m ∧
      Exchange.weight ((μ i) τ) (s₀ d) t α ^ 2 * (∫ z, |χ z ^ 2 * (chartRemainder e t a y (q i) r (φ i) ψ b S α (X τ z) +
        chartDivergence e t a y (q i) r b S α (X τ z))| ∂m) ≤ V * ((μ i) τ)^(-(4:ℝ)/5) * (stripSize m (μ i) (J i) d N e t X ((q i) - r) ((φ i) - ψ) τ)^2) := by
  let w₀ := w (Classical.arbitrary I)
  have ext (i : I) {s : ℝ} (hs : s ∈ Icc t₀ (endTime i)) : s ∈ Icc t₀ Tmax :=
    ⟨hs.1,hs.2.trans (ends i)⟩
  obtain ⟨C₀,bg⟩ := compact_word_bound e (N+1) w₀.slab.chart
    (t₀ := t₀) (t₁ := Tmax) (f := r) (fun _ _ _ => w₀.ref.contDiffAt)
  have g₀ (i : I) := (w i).admissibleSetup hd hN hv (fun s hs => there s (ext i hs))
    (C₀ := C₀) (fun α hα s hs => bg α (Nat.le_succ_of_le hα) s (ext i hs)) hD (emb i) radius
  let Z := Σ i, (w i).Admissible radius
  let pool : Family Z Ω := {
    μ s := ((w s.1).admissibleFamily radius).μ s.2
    J s := ((w s.1).admissibleFamily radius).J s.2
    F s := ((w s.1).admissibleFamily radius).F s.2
    pos s := ((w s.1).admissibleFamily radius).pos s.2
    small s := ((w s.1).admissibleFamily radius).small s.2
    cont s := ((w s.1).admissibleFamily radius).cont s.2
    lo s := ((w s.1).admissibleFamily radius).lo s.2
    hi s := ((w s.1).admissibleFamily radius).hi s.2
    nonneg s := ((w s.1).admissibleFamily radius).nonneg s.2
    boot s := ((w s.1).admissibleFamily radius).boot s.2 }
  have g : Setup m pool d N e t (fun s => X s.2) (fun s => q s.1)
      (fun _ => r) (fun s => φ s.1 - ψ) K B radius C₀ D₀ := by
    refine ⟨hd,hN,hv,fun s => (w s.1).graph,fun _ => w₀.ref,
      fun s => (g₀ s.1).here s.2,fun s => (g₀ s.1).there s.2,
      fun α hα s => (g₀ s.1).background α hα s.2,?_,
      fun α hα s => (g₀ s.1).low α hα s.2,
      ⟨hD,w₀.slab.spatial,w₀.slab.order,fun α hα s => (g₀ s.1).embedding.embedding α hα s.2⟩,
      fun s => (g₀ s.1).spacing s.2⟩
    exact ⟨fun s => (g₀ s.1).energy.chart s.2,fun s => (w s.1).slab.field,
      fun s => (w s.1).slab.position,fun s => (g₀ s.1).energy.identity s.2⟩
  have onTime (s : Z) : (s.2 : ℝ) ∈ Icc t₀ Tmax := ext s.1 s.2.property.1
  have hb : ReferenceBounds e t a y b (fun s : Z => X s.2) (fun _ => r) N := by
    refine ⟨⟨C₀,fun β hβ s => bg β hβ _ (onTime s)⟩,?_⟩
    intro Λ
    have smooth (k : Index κ ι E) (v : ℝ) (hv : v ∈ Icc t₀ Tmax) (z : Ω) :
        ContDiffAt ℝ ∞ (entry b t a y Λ k ∘ r) (X v z) :=
      (entry_smooth t a y Λ k (p.smooth _ (p.inside (there v hv z)))).comp _ w₀.ref.contDiffAt
    choose Ck hCk using fun k => compact_word_bound e N w₀.slab.chart (smooth k)
    obtain ⟨L,hL⟩ := (Set.finite_range Ck).bddAbove
    exact ⟨L,fun α ha k s z => (hCk k α ha.le _ (onTime s) z).trans (hL ⟨k,rfl⟩)⟩
  obtain ⟨B₂,ref₂⟩ := compact_word_bound e 2 w₀.slab.chart
    (t₀ := t₀) (t₁ := Tmax) (f := r) (fun _ _ _ => w₀.ref.contDiffAt)
  let Rj := max 0 (max ((radius+B₂) / Real.sqrt j) (1/width + (radius+B₂)*width))
  have hRj : 0 ≤ Rj := le_max_left _ _
  have hJ (k : κ) (hk : k ≠ t) (s : Z) (z : Ω) :
      |SpatialHits.Jhit e k (q s.1) (X s.2 z)| ≤ Rj * Real.sqrt (pool.J s z) :=
    ((w s.1).spacing_line s.2.property.1 s.2.property.2.2
      (fun α ha => ref₂ α ha _ (onTime s)) hj hw k z
      (fun hz => seg s.1 _ s.2.property.1 z hz k hk)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have equations (s : Z) := hp s.1 _ s.2.property.1
  obtain ⟨Ce,hE,he⟩ := g.all_rows p equations hb (fun s => href _ (onTime s))
  obtain ⟨Lv,Bf,Br,hL,hB,hC,hu⟩ := g.commuted_moments p equations hta hy hradius hJ hb (fun _ => χ)
  obtain ⟨L₁,hL₁,lower⟩ := lower_range e t a y p.compact w₀.test.regular w₀.metric (radius+C₀)
  have low (s : Z) (z : Ω) := lower (q s.1) (w s.1).graph _ ((g₀ s.1).here s.2 z)
    ((w s.1).first_size s.2.property.2.2 (fun z k => bg [k] (by simp) _ (onTime s) z) z)
  obtain ⟨C₁,hC₁,hprobe⟩ := g.probe_control p equations hta hy hJ hL₁
    (fun s => (w s.1).q_continuous s.2.property.1 (equations s))
    (fun s z => ⟨_,_,low s z⟩)
  obtain ⟨B₁,hB₁,hinput⟩ := w₀.test.shared_input
    (m := m) (d := d) (N := N) (e := e) (t := t) (a := a) (y := y) (X := X) (r := r)
    (ψ := ψ) (η := η) (χ := χ) (l := l) (A := A) (U₀ := U₀) (B := B) (C := C) (t₀ := t₀)
  have hgeom :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ τ ∈ Ico t₀ (endTime i),
        stripSize m (μ i) (J i) d N e t X (q i-r) (φ i-ψ) τ ≤ 1 →
        envelope d e (join (q i-r) (φ i-ψ)) X τ ≤ radius → ∀ (α : List κ) (z : Ω),
        |GeoFlux.coefficients (GeoFlux.forms (b.coeff (q i (X τ z))) (S (q i (X τ z)))
          (lines e t a y b (q i) r α (X τ z)) (lineSymm e t a y S (q i) (X τ z)))
          (b.coeff (q i (X τ z))) (lineVariation e t a y b (q i) (X τ z))
          (column (mixed e α (q i-r) (X τ z)))| ≤
        L * μ i τ ^ (-(1:ℝ)/2) * density N α.length (J i τ z)
          (mixed e α (q i-r) (X τ z)) (mixed e α (φ i-ψ) (X τ z)) := by
    have w₀ := w (Classical.arbitrary I)
    obtain ⟨Pg,hPg,hg⟩ := geoRange_exists p.compact w₀.test.regular (radius+C₀)
    obtain ⟨Fg,hFg,hf⟩ := geoFormCost_exists p.compact w₀.test.regular w₀.metric
      (radius+C₀) Pg hPg
    refine ⟨GeometryCost.multiplier ι Pg Fg Rj, GeometryCost.multiplier_nonneg ι hPg hFg hRj, ?_⟩
    intro i τ ht hsize henv α
    have ht' : τ ∈ Icc t₀ (endTime i) := ⟨ht.1,ht.2.le⟩
    have htMax : τ ∈ Icc t₀ Tmax := ⟨ht.1,ht.2.le.trans (ends i)⟩
    have hdq := (w i).first_size (B₀ := C₀) henv
      (fun z k => bg [k] (by simp) τ htMax z)
    have geom : GeometryCost.Setup (J i τ) (fun z => b.coeff (q i (X τ z)))
        (fun z => lineVariation e t a y b (q i) (X τ z))
        (fun z => GeoFlux.forms (b.coeff (q i (X τ z))) (S (q i (X τ z)))
          (lines e t a y b (q i) r α (X τ z)) (lineSymm e t a y S (q i) (X τ z)))
        Pg Fg Rj := by
      refine ⟨hPg,hFg,hRj,(w i).spacing τ ht',?_,?_,?_⟩
      · intro z
        exact hg.at_graph (w i).graph ((w i).here τ ht' z) (hdq z) t a y
          (((w i).slab.jpos τ ht' z).le.trans_eq ((w i).spacing τ ht' z).symm)
          (((w i).spacing τ ht' z).trans_le ((w i).slab.upper τ ht' z))
      · exact fun z => hf.at_graph (w i).graph ((w i).here τ ht' z) (hdq z) t a y r α
      · exact hJ a hta ⟨i,τ,ht',hsize,henv⟩
    intro z
    have hμ := ((w i).slab.lower τ ht' z).trans ((w i).slab.upper τ ht' z)
    exact geom.coefficients ((w i).slab.pos τ ht') hμ ((w i).slab.lower τ ht')
      z N α.length (mixed e α (q i-r) (X τ z)) (mixed e α (φ i-ψ) (X τ z))
  obtain ⟨R,hR,hcoef⟩ := hgeom
  have hcost := sumCost_nonneg ι κ N t (zero_le_one.trans range.derivative.one)
    (zero_le_one.trans w₀.test.major) (zero_le_one.trans w₀.test.metric)
    (zero_le_one.trans w₀.test.one) hB hC (yCost_nonneg ι w₀.test.major Lv)
  have hvol := volumeFactor_nonneg (zero_le_one.trans w₀.test.one) hR
    (geoSourceCost_nonneg ι M H) Lv hE
  refine ⟨L₁,Ce,C₁ * (B₁+1),_,_,hL₁,hE,mul_nonneg hC₁ (add_nonneg hB₁ zero_le_one),
    hcost,hvol,?_⟩
  intro i
  refine ⟨?_,?_,?_⟩
  · intro τ ht hf hz
    let s : Z := ⟨i,τ,ht,hf,hz⟩
    refine ⟨low s,fun α ha => he α ha s,?_⟩
    intro center hcenter
    exact (w i).q_local ht (hp i τ ht) hcenter hB₁ hC₁
      (hinput (w i) τ ht (hp i τ ht) center hcenter) (hprobe s)
  · intro c R' ε k τ ht hF henv h hflux
    have ht' : τ ∈ Icc t₀ (endTime i) := ⟨ht.1,ht.2.le⟩
    obtain ⟨hval,hf,hg⟩ := hu ⟨i,τ,ht',hF,henv⟩
    exact (w i).graph_budget k ht' h hd hN hy (fun z => (href τ (ext i ht') z).eq)
      (hψ τ (ext i ht')) hL (fun β hβ => hval β hβ.le) hf hg hB hC range
      (ref₁ τ ⟨ht.1,ht.2.trans_le (ends i)⟩) henv hflux
  · intro τ ht hf hz α ha
    have ht' : τ ∈ Icc t₀ (endTime i) := ⟨ht.1,ht.2.le⟩
    let s : Z := ⟨i,τ,ht',hf,hz⟩
    have hψ' := (href τ (ext i ht') (Classical.arbitrary Ω)).smooth
    exact (w i).graph_volume_rate ht' (hp i τ ht') hψ' (fun z => (href τ (ext i ht') z).eq)
      hR α ha ((hu s).1 α ha) (he α ha s) (hcoef i τ ht hf hz α)

end
end Cusp.StripNorm
