import SharedBounds
import SharedMargin
import CostScale
import LabelSmall
import RegionFamily
import PrefixRates
import LocalLower
import PairLift

/-!
# A common smallness threshold and a bound on regular time

Use all admissible slices of a family at once. No separation of the
reference spacings is assumed after the reference singularity. Positivity
of the actual spacing bounds the possible delay, even on a provisional
interval. The exterior estimate follows before either energy is improved.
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

variable {c j₀ : ℝ} {left right : Set Ω}
variable [FiniteDimensional ℝ E] {I : Type*} [Nonempty I]
  {endTime : I → ℝ} {Tmax : ℝ}
  {μ : I → ℝ → ℝ} {J : I → ℝ → Ω → ℝ} {q : I → D → Q ι E} {φ : I → D → ℝ}
  {U : I → D → E}

variable {Jt : I → ℝ → Ω → ℝ}

set_option maxHeartbeats 9500000 in
theorem shared_closure
    (w : ∀ i, Window m (μ i) (J i) d N e t a y X (q i) r (φ i) ψ b S (fun _ => 0) χ l
      (U i) A U₀ B C t₀ (endTime i) K M H)
    (ends : ∀ i, endTime i ≤ Tmax)
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hp : ∀ i, ∀ τ ∈ Icc t₀ (endTime i), ∀ z,
      AtPoint e t a y b (q i) r (φ i) l (U i) A U₀ S (X τ z))
    (href : ∀ τ ∈ Icc t₀ Tmax, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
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
    (ref₁ : ∀ s ∈ Ico t₀ Tmax, ∀ z k, ‖directional e k r (X s z)‖ ≤ B₀)
    (hab : ∀ i, t₀ ≤ endTime i) (hc : 0 < c)
    (motion : ∀ i, Spacing.Slab (J i) (Jt i) (μ i) t₀ (endTime i))
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hplane : ∀ s ∈ Icc t₀ Tmax, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hj₀ : 0 < j₀) (hli : ∀ i z, j₀ ≤ J i t₀ z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hl : ∀ i, ∀ s ∈ Icc t₀ (endTime i), ∀ z ∈ left ∪ right, j ≤ J i s z)
    {face : ι → Ω → Ω → Prop} (cut : Ω → ℝ) (hcut : Continuous cut)
    (off : ∀ z, z ∉ left ∪ right → cut z = 0)
    (law : ∀ i, StripIntegration m e a y X χ cut t₀ (endTime i) face)
    (periodic : ∀ i, Periodic face e (q i) r X t₀ (endTime i))
    (horder : 6/5 * s₀ d + (2 * localCost ι M H P + CD)/(2*c) + 1 < 3/20 * (N:ℝ))
    (hr : 0 < radius) (hrc : radius ≤ c/50)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (π : D →L[ℝ] ℝ) (a₀ : ℝ) (lab : Ω → ℝ)
    (hπt : π (e t) = 0) (hπa : π (e a) = 1)
    (hπ : ∀ τ ∈ Icc t₀ Tmax, ∀ z, π (X τ z) - a₀ = lab z)
    (hlab : Continuous lab)
    {rχ : ℝ} (hrχ : 0 < rχ) (hχ : ∀ z, |lab z| ≤ rχ → χ z = 1)
    {tstar : ℝ} (hstar : tstar ∈ Icc t₀ Tmax) (z₀ : Ω)
    (hzero : (r (X tstar z₀)).2.1.1 = 0)
    (hmin : ∀ z, 0 ≤ (r (X tstar z)).2.1.1)
    (hpos : ∀ z, 0 < |lab z| → 0 < (r (X tstar z)).2.1.1) :
    ∃ ρ R ε₀ ε : ℝ, 0 < ρ ∧ ρ ≤ radius ∧ 0 < R ∧ R ≤ 1/2 ∧
    0 < ε₀ ∧ 0 < ε ∧ ∀ i, ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ordinary m N e X (q i - r) (φ i - ψ) t₀ ≤ (ξ*ε₀)^2 →
    (∀ s ∈ Icc t₀ (endTime i), (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q i - r) (fun _ => φ i - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q i - r) (fun _ => φ i - ψ) s z ∂m)) ≤ (ξ*ε) ^ 2) →
    ∀ τ ∈ Icc t₀ (endTime i), stripSize m (μ i) (J i) d N e t X (q i - r) (φ i - ψ) τ ≤ ξ*R ∧
      envelope d e (join (q i - r) (φ i - ψ)) X τ ≤ ξ * (ρ / 2) ∧
      c * (τ-tstar) ≤ ξ * (ρ / 2) ∧ c * (tstar-τ) ≤ μ i τ + ξ * (ρ / 2) := by
  let w₀ := w (Classical.arbitrary I)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp p.compact
  obtain ⟨f,lift⟩ := w₀.test.region_family p w₀.metric hadj
  have there (s : ℝ) (hs : s ∈ Icc t₀ Tmax) (z : Ω) := interior_subset (inside s hs z)
  obtain ⟨L₁,Ce,Cq,A₁,V,hL₁,hE,hQ,hA₁,hV,parts⟩ :=
    shared_estimates w ends hd hN p hv hradius there hta hy hp href hψ hD emb hj hw seg range ref₁
  let Γ := mqCost L₁ H ^ 2 * Cq
  have hΓ : 0 ≤ Γ := mul_nonneg (sq_nonneg _) hQ
  obtain ⟨L,r₀,hcoef,hr₀,low⟩ := w₀.test.shared_center
    (m := m) (d := d) (N := N) (e := e) (t := t) (a := a) (ψ := ψ)
    (χ := χ) (l := l) (A := A) (U₀ := U₀) (B := B) (C := C)
    p radius hc w₀.slab.chart w₀.ref w₀.metric inside lift hy hj hw
  obtain ⟨D₁,hD₁,upperEdge⟩ := w₀.test.shared_collar
    (m := m) (d := d) (N := N) (e := e) (t := t) (a := a) (y := y) (X := X) (r := r)
    (ψ := ψ) (χ := χ) (l := l) (A := A) (U₀ := U₀) (B := B) (C := C) (t₀ := t₀)
    p.compact w₀.metric hj hL hR cut hcut off
  obtain ⟨D₂,hD₂,lowerEdge⟩ := w₀.test.shared_lower_collar
    (m := m) (d := d) (N := N) (e := e) (t := t) (a := a) (y := y) (X := X) (r := r)
    (ψ := ψ) (χ := χ) (l := l) (A := A) (U₀ := U₀) (B := B) (C := C) (t₀ := t₀)
    p.compact w₀.metric hL hR cut hcut off
  have hhigh : 0 ≤ 2 * localCost ι M H P + CD :=
    add_nonneg (mul_nonneg zero_le_two (localCost_pos ι M H P).le) range.flux.nonneg
  have hM := zero_le_one.trans w₀.test.major
  have hH := w₀.test.metric
  have hD₀ : 0 ≤ LowTest.Point.errorConstant L H := by
    unfold LowTest.Point.errorConstant
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans
      (le_max_left _ _)) _)) (zero_le_one.trans hH)
  obtain ⟨ζ,ν,δ,_,hν,hδ,hδχ,hsmall,realize⟩ :=
    select_costs (d := d) (N := N) hhigh horder hc (half_pos hc) f.cM_pos hD₀
      (show 0 < Γ + 1 from by positivity) hM hH hrχ (2 * L * H)
  obtain ⟨η,hwη⟩ := label_weight π a₀ hπt hπa (zero_lt_one.trans_le hν) hδ
  let g := fun z => (r (X tstar z)).2.1.1
  have hx : Continuous (X tstar) := w₀.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous g := (w₀.ref.continuous.comp hx).snd.fst.fst
  obtain ⟨jδ,hjδ,sep⟩ := label_separation hlab hg hpos hδ
  have delay := reference_delay hc w₀.slab.chart w₀.ref velocity hplane hstar z₀ hzero
  let ρ := min (min radius r₀) jδ
  have hρ : 0 < ρ := lt_min (lt_min hr hr₀) hjδ
  have hρ₁ : ρ ≤ min radius r₀ := min_le_left _ _
  have hρ₂ := hρ₁.trans (min_le_left _ _)
  have hρ₃ : ρ ≤ jδ := min_le_right _ _
  have hmeas : MeasurableSet {z | |lab z| ≤ δ} :=
    (isClosed_le hlab.abs continuous_const).measurableSet
  let A₂ := A₁ + ((topWords κ N).card : ℝ) * (V + D₁)
  have hA : 0 ≤ A₂ := add_nonneg hA₁ (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hV hD₁))
  let W₀ := ((lowWords κ N).card : ℝ) * V + ((lowWords κ N).card : ℝ) * D₂
  have hW₀ : 0 ≤ W₀ := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hV)
    (mul_nonneg (Nat.cast_nonneg _) hD₂)
  let W₁ := W₀ + ((lowWords κ N).card : ℝ) *
    ((lowerProductCost ι L₁ + outerCost ι L₁ jδ) * (3 + Ce + (Fintype.card ι : ℝ)))
  have hW : 0 ≤ W₁ := add_nonneg hW₀ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (add_nonneg (lowerProductCost_nonneg ι hL₁) (outerCost_nonneg ι hL₁ hjδ))
    (add_nonneg (add_nonneg (by norm_num) hE) (Nat.cast_nonneg _))))
  have hK := zero_le_one.trans w₀.test.one
  have hB : 0 ≤ volumeCost ι L H ν δ jδ 1 * testedCost M H + W₁ :=
    add_nonneg (mul_nonneg (volumeCost_nonneg ι hcoef hH (zero_le_one.trans hν)
      hδ.le hjδ zero_lt_one) hK) hW
  obtain ⟨R,hR₀,hR₁,E₀,hE₀,hsize⟩ :=
    label_small (mul_nonneg w₀.slab.constant (Nat.cast_nonneg B.card)) hc hρ
  obtain ⟨ε,hε,hcost⟩ := realize hA hB hR₀ hK
  obtain ⟨hsε,k,hkL,hkc,hkM,hkD,hkA,hkG,hkν,hkδ,ha,hb,_⟩ := hcost ε hε.le le_rfl
  obtain ⟨E₁,hE₁,hscale⟩ := entrance_scale hj₀ hε
  have hε₀ := lt_min hE₀ hE₁
  refine ⟨ρ,R,min E₀ E₁,ε,hρ,hρ₂,hR₀,hR₁,hε₀,hε,?_⟩
  intro i ξ hξ hξ₁ hi he
  obtain ⟨hu,h₁,hscl,hth⟩ := scale_sizes hξ hξ₁ hR₀.le hR₁ hsε
    (hscale _ hε₀.le (min_le_right _ _)) (hsize _ (min_le_left _ _))
  have ht₀ := hth.trans (mul_le_of_le_one_left (half_pos hρ).le hξ₁)
  have hB' :
      volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H + W₁ ≤ k.B := by rw [hkν,hkδ,hb]
  have hG' : Γ ≤ k.G := (le_add_of_nonneg_right zero_le_one).trans_eq hkG.symm
  have inc {s : ℝ} (hs : s ∈ Icc t₀ (endTime i)) : s ∈ Icc t₀ Tmax :=
    ⟨hs.1,hs.2.trans (ends i)⟩
  have neg (s : ℝ) (hs : s ∈ Icc t₀ (endTime i)) (z : Ω) :
      (b.model (r (X s z))).L (b.coeff (r (X s z))).R ≤ -c := by
    rw [← (w i).reference_rate_eq (fun v hv => there v (inc hv))
      (fun v hv => href v (inc hv)) s hs z]
    obtain ⟨h₀,_⟩ := hplane s (inc hs) z
    linarith only [h₀,hc]
  have rate := (w i).reference_fall hc (motion i)
    (fun s hs => hplane s (inc ⟨hs.1,hs.2.le⟩))
  have near (τ : ℝ) (ht : τ ∈ Icc t₀ (endTime i)) (bnd : ℝ)
      (hz : envelope d e (join (q i-r) (φ i-ψ)) X τ ≤ bnd) :
      -bnd ≤ (r (X τ z₀)).2.1.1 := by
    have h := (abs_le.mp ((w i).spacing_deviation ht hz z₀)).2
    linarith only [h,(w i).slab.jpos τ ht z₀]
  have hex (τ : ℝ) (ht : τ ∈ Ico t₀ (endTime i))
      (hz : envelope d e (join (q i-r) (φ i-ψ)) X τ ≤ ρ)
      (z : Ω) (hout : z ∉ {z | |lab z| ≤ δ}) : jδ ≤ J i τ z := by
    have ht' : τ ∈ Icc t₀ (endTime i) := ⟨ht.1,ht.2.le⟩
    have hsep : 4*jδ ≤ (r (X tstar z)).2.1.1 := sep z (lt_of_not_ge hout)
    have hdrop := (delay τ (inc ht') ρ hρ.le (near τ ht' ρ hz)).2.2 z
    have hdist := (abs_le.mp ((w i).spacing_deviation ht' hz z)).1
    linarith only [hsep,hdrop,hdist,hρ₃]
  let w' : Window m (μ i) (J i) d N e t a y X (q i) r (φ i) ψ b S η χ l (U i)
      A U₀ B C t₀ (endTime i) K M H :=
    { (w i) with multiplier := fun _ _ _ => hwη.smooth.contDiffAt,
                 small := fun _ _ _ => hwη.small hM hsmall _ }
  have range' : HighRange b S t a y K (ρ + (radius+B₀-ρ)) P CD := by
    rw [show ρ + (radius+B₀-ρ) = radius+B₀ by ring]
    exact range
  have ref' (s : ℝ) (hs : s ∈ Ico t₀ (endTime i)) (z : Ω) (n : κ) :
      ‖directional e n r (X s z)‖ ≤ radius+B₀-ρ :=
    (ref₁ s ⟨hs.1,hs.2.trans_le (ends i)⟩ z n).trans (by linarith only [hρ₂])
  have result : ∀ τ ∈ Icc t₀ (endTime i),
      stripSize m (μ i) (J i) d N e t X (q i-r) (φ i-ψ) τ ≤ ξ * R ∧
      envelope d e (join (q i-r) (φ i-ψ)) X τ ≤ ξ * (ρ/2) := by
    suffices out : ∀ τ ∈ Icc t₀ (endTime i),
        stripSize m (μ i) (J i) d N e t X (q i-r) (φ i-ψ) τ ≤ ξ * R ∧
        envelope d e (join (q i-r) (φ i-ψ)) X τ ≤
          C * B.card * (ξ * min E₀ E₁) + 2 * (C * B.card * (ξ * R)) / c from
      fun τ ht => ⟨(out τ ht).1,(out τ ht).2.trans hth⟩
    refine w'.close_on_prefixes (f := f) (k.scale ξ) (hab i) hc (motion i)
      (fun s ht hz z => (rate s ht (hz.trans (hρ₂.trans hrc)) z).1)
      (fun s ht hz z => (rate s ht (hz.trans (hρ₂.trans hrc)) z).2)
      hj₀ (hli i) (mul_nonneg hξ hε₀.le) hi hscl h₁ (mul_nonneg hξ hR₀.le) hu hρ ht₀
      hL hR hoff hj (hl i) he hmeas hkM range' hkL hkD hcoef hjδ hex ref' ?_
    intro v hv' tmp τ ht
    have hto : τ ∈ Ico t₀ (endTime i) := ⟨ht.1,ht.2.trans_le hv'.2⟩
    have ht' : τ ∈ Icc t₀ (endTime i) := ⟨ht.1,hto.2.le⟩
    obtain ⟨hf,hz⟩ := tmp τ ⟨ht.1,ht.2.le⟩
    have hw' : LabelWeight e t a π a₀ k.ν k.δ η := by rw [hkν,hkδ]; exact hwη
    have hcut' (z : Ω) (hz' : |lab z| ≤ k.δ) : χ z = 1 :=
      hχ z (hz'.trans (hkδ.le.trans hδχ.le))
    have hlow := low (w i) (ends i) neg (seg i) τ ht' (hz.trans hρ₁) hf (k.scale ξ)
      hkc hw' (hπ τ (inc ht')) hcut' (hp i τ ht')
    rw [show (k.scale ξ).δ = δ from hkδ] at hlow
    obtain ⟨hparts,hpair,hvol⟩ := parts i
    obtain ⟨hb₀,her,hq⟩ := hparts τ ht' hf (hz.trans hρ₂)
    have hbudget : ((lowWords κ N).card : ℝ) *
        ((lowerProductCost ι L₁ + outerCost ι L₁ jδ) * (3 + Ce + (Fintype.card ι : ℝ))) ≤
        k.B - volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H - W₀ := by
      unfold W₁ at hB'
      linarith only [hB']
    have hlocal := w'.local_from_q (k.scale ξ) ht' hy hmeas hjδ (hex τ hto hz) hL₁ hE
      hb₀ her (hq _ hmeas) hkA.ge hG' hbudget hlow
    have h₁' : 1 ≤ 1 + 1/j := le_add_of_nonneg_right (one_div_nonneg.mpr hj.le)
    have hplain : ∀ z, 0 ≤ plain N e X (fun _ => q i-r) (fun _ => φ i-ψ) τ z := fun _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)
    have hside := (le_mul_of_one_le_left
      (add_nonneg (integral_nonneg (μ := m.restrict left) hplain)
        (integral_nonneg (μ := m.restrict right) hplain)) h₁').trans (he τ ht')
    have hstate := w'.restore_state (V₀ := ((lowWords κ N).card : ℝ) * V) (k.scale ξ)
      (law i) (periodic i) hcut ht' (w'.multiplier τ ht') hD₂
      (lowerEdge w' τ ht' (ξ*ε) hside) hlocal
    obtain ⟨s⟩ := w'.restore_sources (A₁ := A₁) (k.scale ξ)
      (law i) (periodic i) hcut ht' hV hD₁ ha.ge (hvol τ hto hf (hz.trans hρ₂))
      (upperEdge w' (hl i) τ ht' (ξ*ε) (he τ ht')) hstate
    have hflux := w'.integral_budget ht' s.h s.high
    exact ⟨⟨s.h,hpair (k.scale ξ) τ hto hf (hz.trans hρ₂) s.h hflux,
      s.multiplier,s.compress,s.drift,s.matrix,s.other⟩⟩
  intro τ ht
  obtain ⟨hF,hz⟩ := result τ ht
  have herr := mul_nonneg hξ (half_pos hρ).le
  obtain ⟨hafter,hbefore,_⟩ := delay τ (inc ht) _ herr (near τ ht _ hz)
  refine ⟨hF,hz,hafter,?_⟩
  rcases le_total τ tstar with h | h
  · obtain ⟨z,hz₀⟩ := ((motion i).least τ ht).1
    have hd₀ := (abs_le.mp ((w i).spacing_deviation ht hz z)).1
    linarith only [hbefore h z,hmin z,hz₀,hd₀]
  exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)).trans
    (add_nonneg ((w i).slab.pos τ ht).le herr)

/-- Apply this to any subfamily of intervals for which the same error
bound holds. No choice of a continuously varying minimizing point is
required, and the minimum can be attained at different labels. -/
theorem lifetime_bracket {Y : Type*} {b m : Y → ℝ} {T tstar err : ℝ}
    (hc : 0 < c) (hT : IsLUB (Set.range b) T)
    (loss : ∀ δ : ℝ, 0 < δ → ∃ i, m i < δ)
    (bound : ∀ i, c * (b i-tstar) ≤ err ∧ c * (tstar-b i) ≤ m i + err) :
    |T-tstar| ≤ err / c := by
  have late : T ≤ tstar + err / c := by
    apply hT.2
    rintro _ ⟨i,rfl⟩
    have h : b i - tstar ≤ err / c := (le_div_iff₀ hc).mpr (by
      rw [mul_comm]
      exact (bound i).1)
    linarith only [h]
  have early : c * (tstar-T) ≤ err := by
    by_contra! h
    obtain ⟨i,hi⟩ := loss _ (sub_pos.mpr h)
    have hiT : b i ≤ T := hT.1 (Set.mem_range_self i)
    have hmono := mul_le_mul_of_nonneg_left (sub_le_sub_left hiT tstar) hc.le
    linarith only [hi,hmono,(bound i).2]
  have h : tstar-T ≤ err / c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact early)
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [late]⟩

end
end Cusp.StripNorm
