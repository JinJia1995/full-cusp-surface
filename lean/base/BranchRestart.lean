import RegBox

/-!
# Restart at positive spacing

Every physical derivative on the branch can be computed by applying
one graph derivative and multiplying by a function of the spacing and
slopes. Compactness gives a common bound for these functions at every
order used in the regular local problem. No bound for the higher
derivatives of the actual physical solution enters the argument.
-/
namespace Cusp.StripNorm
open Set Filter Frame Weights Chain Entry FromGraph
open scoped Topology ContDiff
noncomputable section

variable {κ ι E : Type} {D I : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ}
  {K : Set (Q ι E)} {j : ℝ}

/- Invert the first derivative identities on a neighborhood. -/
omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem inverse_columns {φ : D → ℝ} {x : D} {q : D → Q ι E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : D → F}
    (ha : l (e a) = 1) (hy : ∀ r, l (e (y r)) = 0)
    (hφ : ContDiff ℝ ∞ φ)
    (hA : directional e a φ =ᶠ[𝓝 x] fun z => (q z).2.1.1)
    (hY : ∀ r, directional e (y r) φ =ᶠ[𝓝 x] fun z => (q z).2.1.2 r)
    (hj : 0 < (q x).2.1.1)
    (hw : ContDiffAt ℝ ∞ w (graphMap e a l φ x)) :
    ((fun z => ((q z).2.1.1)⁻¹ • directional e a (w ∘ graphMap e a l φ) z) =ᶠ[𝓝 x]
      directional e a w ∘ graphMap e a l φ) ∧
    ∀ r, (fun z => directional e (y r) (w ∘ graphMap e a l φ) z +
      (-(q z).2.1.2 r) • (directional e a w (graphMap e a l φ z))) =ᶠ[𝓝 x]
      directional e (y r) w ∘ graphMap e a l φ := by
  have hx : ContinuousAt (graphMap e a l φ) x :=
    (graphMap_deriv e a l ((contDiff_infty_iff_fderiv.mp hφ).1 x)).continuousAt
  have hd (k : κ) : directional e k (w ∘ graphMap e a l φ) =ᶠ[𝓝 x]
      fun z => directional e k w (graphMap e a l φ z) +
       (directional e k φ z - l (e k)) • directional e a w (graphMap e a l φ z) := by
    filter_upwards [hx.eventually (diff_near hw)] with z hz
    exact entry_pull k ((contDiff_infty_iff_fderiv.mp hφ).1 z) hz EventuallyEq.rfl
  constructor
  · have pos : ∀ᶠ z in 𝓝 x, 0 < directional e a φ z :=
      (Composition.smooth e [a] hφ).continuous.continuousAt.eventually
        (lt_mem_nhds (show 0 < directional e a φ x by rw [hA.eq_of_nhds]; exact hj))
    filter_upwards [hA,pos,hd a] with z hz hp hd'
    simp only [Function.comp_apply] at hd' ⊢
    rw [hd',ha,← hz,sub_smul,one_smul,add_sub_cancel,inv_smul_smul₀ hp.ne']
  · intro r
    filter_upwards [hY r,hd (y r)] with z hz hd'
    simp only [Function.comp_apply] at hd' ⊢
    rw [hd',hy r,sub_zero,hz,neg_smul,add_neg_cancel_right]

variable [DecidableEq κ]
  {x : I → D} {φ : I → D → ℝ} {q : I → D → Q ι E} {w : I → D → E}
  {N p : ℕ}

/- Compare a field with itself in the jet calculus. Its reference
component carries the uniform bound. Prepending a physical derivative
costs one graph derivative. -/
set_option maxHeartbeats 2500000 in
theorem inverse_word (ha' : a ≠ t) (ha : l (e a) = 1) (hy : ∀ r, l (e (y r)) = 0)
    (dirs : ∀ k, k ≠ t → k = a ∨ ∃ r, y r = k)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hA : ∀ i, directional e a (φ i) =ᶠ[𝓝 (x i)] fun z => (q i z).2.1.1)
    (hY : ∀ i r, directional e (y r) (φ i) =ᶠ[𝓝 (x i)] fun z => (q i z).2.1.2 r)
    (hK : IsCompact K) (here : ∀ i, q i (x i) ∈ K)
    (pos : ∀ z ∈ K, 0 < z.2.1.1)
    (hq : Jet e t x x (fun _ => 0) N 0 N 0 q q)
    (hw : ∀ i, ContDiffAt ℝ ∞ (w i) (graphMap e a l (φ i) (x i)))
    (α : List κ) (ht : t ∉ α) (hn : p + α.length ≤ N)
    (h : Jet e t x x (fun _ => 0) N p α.length 0
      (fun i => w i ∘ graphMap e a l (φ i)) (fun i => w i ∘ graphMap e a l (φ i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖mixed e α (w i) (graphMap e a l (φ i) (x i))‖ ≤ C := by
  induction α generalizing p w with
  | nil =>
    obtain ⟨C,hC,bound⟩ := h.value
    exact ⟨C,hC,fun i => (bound i).1⟩
  | cons k α ih =>
    rw [List.length_cons] at hn h
    have hk : k ≠ t := fun he => ht (List.mem_cons.mpr (Or.inl he.symm))
    have ht' : t ∉ α := fun hm => ht (List.mem_cons.mpr (Or.inr hm))
    have hs := hq.weaken le_rfl (show α.length ≤ N by omega) le_rfl
    have hc : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun u : Q ι E => (u.2.1.1)⁻¹) z :=
      fun z hz => (contDiffAt_id (x := z)).snd.fst.fst.inv (pos z hz).ne'
    have hJ := hs.comp (by omega) hK here here hc
    have h₀ := h.dir a (by simp [fee,ha'])
    rw [Nat.zero_sub] at h₀
    have h₁ := hJ.smul (q := p+1) h₀ (by omega)
    rw [zero_add] at h₁
    have col (i) := inverse_columns ha hy (hφ i) (hA i) (hY i)
      (pos _ (here i)) (hw i)
    have hx := h₁.congr (fun i => (col i).1) (fun i => (col i).1)
    simp only [mixed_cons]
    refine ih (p := p+1) (w := fun i => directional e k (w i))
      (fun i => dir_smooth e k (hw i)) ht' (by omega) ?_
    rcases dirs k hk with he|⟨r,he⟩
    · subst k
      exact hx
    · subst k
      have hr : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun u : Q ι E => -u.2.1.2 r) z :=
        fun z _ => (contDiffAt_pi.mp (contDiffAt_id (x := z)).snd.fst.snd r).neg
      have hR := hs.comp (by omega) hK here here hr
      have h₂ := hR.smul (q := p+1) hx (by omega)
      rw [zero_add] at h₂
      have h₄ := h.dir (y r) (by simp [fee,hk])
      rw [Nat.zero_sub] at h₄
      have h₃ := h₄.add h₂
      exact h₃.congr (fun i => (col i).2 r) (fun i => (col i).2 r)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  {t₀ T Tmax ε : ℝ} {r : D → Q ι E} {X : ℝ → Ω → D}

/- A single margin gives a compact range from the zeroth graph bound. -/
theorem restart_radius (K : Set (Q ι E))
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc t₀ Tmax, ∀ z w, ‖w - r (X s z)‖ ≤ ε → w ∈ K := by
  have hcont : Continuous (fun v : Q ι E × (ℝ × Ω) => v.1 + r (X v.2.1 v.2.2)) :=
    continuous_fst.add (hr.continuous.comp (hX.comp continuous_snd))
  have he : ∀ᶠ v in 𝓝 (0 : Q ι E), ∀ z ∈ Icc t₀ Tmax ×ˢ (univ : Set Ω),
      v + r (X z.1 z.2) ∈ interior K := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro z hz
    refine (hcont.tendsto (0,z)).eventually (isOpen_interior.mem_nhds ?_)
    simpa only [zero_add] using inside z.1 hz.1 z.2
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro s hs z w hw
  have hm : w - r (X s z) ∈ Metric.closedBall (0 : Q ι E) ε := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hw
  apply interior_subset
  simpa only [sub_add_cancel] using hball hm (s,z) ⟨hs,mem_univ _⟩

variable [Fintype κ] [DecidableEq ι] [Nonempty Ω]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D} {ψ : D → ℝ}
  {d : ℕ} {J : ℝ → Ω → ℝ}

/- Apply the spatial inverse rule to all physical words up to the
local existence order, on all time slices at once. -/
set_option maxHeartbeats 5500000 in
theorem restart_bounds
    (g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
    (hs : ∀ v z, ContDiffAt ℝ ∞ (g v).U (graphMap e a l (g v).φ (X v z)))
    (ha : l (e a) = 1) (hy : ∀ i, l (e (y i)) = 0)
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (hψ : ContDiff ℝ ∞ ψ) (hk : IsCompact K)
    (hta : a ≠ t) (dirs : ∀ i, i ≠ t → i = a ∨ ∃ r, y r = i)
    (hε : ∀ s ∈ Icc t₀ Tmax, ∀ z w, ‖w - r (X s z)‖ ≤ ε → w ∈ K)
    (stop : ∀ v, (g v).stop = ↑v)
    (agree : ∀ v, graphJ (g v).q X v = J v)
    (low : ∀ v, (g v).low d ψ v ≤ ε)
    (hj : 0 < j) (gap : ∀ s ∈ Ico t₀ T, j ≤ leastSpacing J s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : Ico t₀ T) z,
      (g v).U (graphMap e a l (g v).φ (X v z)) ∈ Prod.fst '' K ∧
      j ≤ J v z ∧ J v z ≤ M ∧
      ∀ α ∈ Cell.spatialWords t (2*sob d+2),
        ‖mixed e α (g v).U (graphMap e a l (g v).φ (X v z))‖ ≤ M := by
  let m := 2*sob d+2
  have hm : m < 7*sob d := by unfold m sob; omega
  have hv (v : Ico t₀ T) : (v : ℝ) ∈ Icc t₀ (g v).stop := ⟨v.property.1,(stop v).ge⟩
  have ht (v : Ico t₀ T) : (v : ℝ) ∈ Icc t₀ Tmax := (stop v) ▸ (g v).time
  have heq (v : Ico t₀ T) (z : Ω) := (g v).eqn v (hv v) z
  have inK (v : Ico t₀ T) (z) := hε v (ht v) z _ ((g v).close_value hψ hX (low v) z)
  have lower (v : Ico t₀ T) (z : Ω) : j ≤ J v z := by
    have hc : Continuous (J v) := by
      rw [← agree v]
      exact (((g v).initial z).graph.continuous.comp
        (hX.comp (continuous_const.prodMk continuous_id))).snd.fst.fst
    exact (gap v v.property).trans (csInf_le (isCompact_range hc).bddBelow (mem_range_self z))
  let B := K ∩ {u : Q ι E | j ≤ u.2.1.1}
  have hb : IsCompact B := hk.inter_right (isClosed_le continuous_const continuous_snd.fst.fst)
  let Y := Ico t₀ T × Ω
  let z := fun i : Y => X i.1 i.2
  let Q₁ := fun i : Y => (g i.1).q
  let φ := fun i : Y => (g i.1).φ
  let w := fun i : Y => (g i.1).U
  have here (i : Y) : Q₁ i (z i) ∈ B := by
    refine ⟨inK i.1 i.2,?_⟩
    change j ≤ graphJ (g i.1).q X i.1 i.2
    rw [agree]
    exact lower i.1 i.2
  obtain ⟨L,hL⟩ := compact_word_bound e m hX (t₀ := t₀) (t₁ := Tmax) (f := r)
    (fun _ _ _ => hr.contDiffAt)
  have hq : Jet e t z z (fun _ => 0) m 0 m 0 Q₁ Q₁ := by
    have hQ (i : Y) := (heq i.1 i.2).graph
    refine ⟨fun i => (hQ i).contDiffAt,fun i => (hQ i).contDiffAt,?_⟩
    intro α hα _
    have hp : 0 ≤ max 0 (ε+L) := le_max_left _ _
    refine ⟨_,hp,?_⟩
    intro i
    have h := heq i.1 i.2
    have hf : ContDiff ℝ ∞ ((g i.1).q - r) := h.graph.sub h.ref
    have hg : ContDiff ℝ ∞ ((g i.1).φ - ψ) := h.position.sub hψ
    have hd := (envelope_le d e (join_smooth hf hg) hX).mp (low i.1)
      α (hα.trans_lt hm) i.2
    rw [join_mixed e α hf hg,mixed_sub e α h.graph h.ref,Pi.sub_apply] at hd
    have h₁ : ‖mixed e α (Q₁ i) (z i) - mixed e α r (z i)‖ ≤ ε :=
      (norm_fst_le _).trans hd
    have h₂ : ‖mixed e α (Q₁ i) (z i)‖ ≤ max 0 (ε+L) :=
      (sub_le_iff_le_add.mp (norm_sub_norm_le (mixed e α (Q₁ i) (z i)) (mixed e α r (z i)))).trans
        ((add_le_add h₁ (hL α hα i.1 (ht i.1) i.2)).trans (le_max_right _ _))
    exact ⟨h₂,fun _ => h₂,by simp⟩
  have hbase : Jet e t z z (fun _ => 0) m 0 m 0
      (fun i => w i ∘ graphMap e a l (φ i)) (fun i => w i ∘ graphMap e a l (φ i)) := by
    have hf : ∀ q ∈ B, ContDiffAt ℝ ∞ (@Prod.fst E (Normal.Geometry ι × Normal.State ι E)) q :=
      fun _ _ => contDiffAt_id.fst
    exact (hq.comp (by omega) hb here here hf).congr
      (fun i => (heq i.1 i.2).chart.physical.pull) (fun i => (heq i.1 i.2).chart.physical.pull)
  let W := Cell.spatialWords t m
  have word (α : W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Y,
      ‖mixed e α.val (w i) (graphMap e a l (φ i) (z i))‖ ≤ C := by
    obtain ⟨hlen,hsp⟩ := Cell.mem_spatialWords.mp α.property
    exact inverse_word (p := 0) (w := w) (φ := φ) hta ha hy dirs
      (fun i => (heq i.1 i.2).position) (fun i => (heq i.1 i.2).chart.phi_a)
      (fun i => (heq i.1 i.2).chart.phi_y) hb here (fun _ hu => hj.trans_le hu.2) hq
      (fun i => hs i.1 i.2) α.val hsp (by omega) (hbase.weaken le_rfl hlen le_rfl)
  choose C hC using word
  have hn (α) := (hC α).1
  have hsum : 0 ≤ ∑ α, C α := Finset.sum_nonneg (fun α _ => hn α)
  have cont : Continuous (fun q : Q ι E => q.2.1.1) := continuous_snd.fst.fst
  obtain ⟨P,hP⟩ := hk.bddAbove_image cont.continuousOn
  refine ⟨max P (∑ α, C α),hsum.trans (le_max_right _ _),?_⟩
  intro v r₀
  refine ⟨⟨_,inK v r₀,(heq v r₀).chart.physical.pull.eq_of_nhds⟩,lower v r₀,?_,?_⟩
  · rw [← agree]
    exact (hP ⟨_,inK v r₀,rfl⟩).trans (le_max_left _ _)
  · intro α hα
    let i : W := ⟨α,hα⟩
    have hle : C i ≤ ∑ β, C β :=
      Finset.single_le_sum (fun β _ => hn β) (Finset.mem_univ i)
    exact ((hC i).2 (v,r₀)).trans (hle.trans (le_max_right _ _))

open MeasureTheory
variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z}

/-- A local physical solution based on the given time slice. It
does not have to be provided with an inverse graph. -/
def CauchyStep (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (A : E → E →L[ℝ] E) (period : ι → D) (domain : Set E)
    (Y : ℝ → Z → D) (s r : ℝ) (f : Z → E) (U : D → E) : Prop :=
  (∀ z, U (Y s z) = f z) ∧ (∀ i, Function.Periodic U (period i)) ∧
    ∀ τ ∈ Icc s r, ∀ z, let x := Y τ z
      U x ∈ domain ∧ ContDiffAt ℝ ∞ U x ∧
      mixed e [t] U x + A (U x) (mixed e [a] U x) +
        (∑ i, b.D i (U x) (mixed e [y i] U x)) = 0

/- Join two physical solutions at an interior time of their common
interval. Equality in a neighborhood of every point of the joining
slice gives smoothness and the equation there. -/
omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] [MeasurableSpace Z] in
theorem CauchyStep.paste {D₀ : Set E} {Y : ℝ → Z → D}
    {s v r w : ℝ} {f h : Z → E} {U V : D → E}
    (left : CauchyStep e t a y b A period D₀ Y t₀ r f U)
    (right : CauchyStep e t a y b A period D₀ Y v w h V)
    {clock : D → ℝ} (hc : Continuous clock)
    (read : ∀ τ z, clock (Y τ z) = τ)
    (periodic : ∀ i, Function.Periodic clock (period i))
    (start : t₀ ≤ v) (after : v < s) (before : s < r)
    (seam : ∀ z, U =ᶠ[𝓝 (Y s z)] V) :
    ∃ W, CauchyStep e t a y b A period D₀ Y t₀ w f W := by
  let W : D → E := fun x => if clock x ≤ s then U x else V x
  refine ⟨W,?_,?_,?_⟩
  · intro z
    unfold W
    rw [read,if_pos (start.trans after.le),left.1]
  · intro i x
    unfold W
    rw [periodic i x,left.2.1 i x,right.2.1 i x]
  · intro τ ht z
    obtain ⟨F,eq,hF⟩ : ∃ F : D → E, W =ᶠ[𝓝 (Y τ z)] F ∧
        (let x := Y τ z
         F x ∈ D₀ ∧ ContDiffAt ℝ ∞ F x ∧
         mixed e [t] F x + A (F x) (mixed e [a] F x) +
           (∑ i, b.D i (F x) (mixed e [y i] F x)) = 0) := by
      rcases lt_trichotomy τ s with low | same | high
      · refine ⟨U,?_,left.2.2 τ ⟨ht.1,(low.trans before).le⟩ z⟩
        have l : clock (Y τ z) < s := by rwa [read]
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds l)] with x hx
        exact if_pos (le_of_lt hx)
      · subst τ
        refine ⟨U,?_,left.2.2 s ⟨ht.1,before.le⟩ z⟩
        filter_upwards [seam z] with x hx
        unfold W
        split
        · rfl
        · exact hx.symm
      · refine ⟨V,?_,right.2.2 τ ⟨(after.trans high).le,ht.2⟩ z⟩
        have l : s < clock (Y τ z) := by rwa [read]
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds l)] with x hx
        exact if_neg (not_le.mpr hx)
    refine ⟨eq.eq_of_nhds.symm ▸ hF.1,hF.2.1.congr_of_eventuallyEq eq,?_⟩
    have der (i : κ) := (Germ.mixed_eventuallyEq e [i] eq).eq_of_nhds
    simp only [der,eq.eq_of_nhds]
    exact hF.2.2

/- The measure space can describe an unbounded physical slice. Only the
central region has a prescribed finite volume. An individual regular
trace has finite energy. The uniform exterior bound is relative to the
fixed state profile. The local physical Cauchy theorem is used
only on a single slice, with a time uniform on bounded sets. -/
structure RestartData
    (g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
    (d : ℕ) (K : Set (Q ι E)) (m : Measure Z) where
  Y : Ico t₀ T → Z → D
  center : Ico t₀ T → Set Z
  base : D → E
  outer : Set E
  domain : Set E
  L : ℝ
  bounded : 0 ≤ L
  compact : IsCompact outer
  safe : Prod.fst '' K ∪ outer ⊆ domain
  smooth : ∀ v z, ContDiffAt ℝ ∞ (g v).U (graphMap e a l (g v).φ (X v z))
  measurable : ∀ v, MeasurableSet (center v)
  finite : ∀ v, m (center v) < ⊤
  volume : ∀ v, m.real (center v) ≤ L
  cover : ∀ v, ∀ z ∈ center v, ∃ p, graphMap e a l (g v).φ (X v p) = Y v z
  away : ∀ v, ∀ z ∉ center v, (g v).U (Y v z) ∈ outer
  profile : ∀ v, ∀ z ∈ center v, ∀ α ∈ Cell.spatialWords t (2*sob d+2),
    ‖mixed e α base (Y v z)‖ ≤ L
  regular : ∀ v, Integrable (fun z =>
    spatialDensity e t (2*sob d+1) (g v).U base (Y v z)) m
  exterior : ∀ v, (∫ z in (center v)ᶜ,
    spatialDensity e t (2*sob d+1) (g v).U base (Y v z) ∂m) ≤ L
  slices : ℝ → Z → D
  data : Z → E
  maximal : ∀ w : ℝ, t₀ ≤ w → w ≤ Tmax → ∀ U : D → E,
    CauchyStep e t a y b A period domain slices t₀ w data U → w ≤ T
  continue_bounded : ∀ H : Set E, IsCompact H → H ⊆ domain →
    ∀ M : ℝ, 0 ≤ M → ∃ τ : ℝ, 0 < τ ∧ ∀ v : Ico t₀ T,
      (∀ z, (g v).U (Y v z) ∈ H) →
      (∫ z, spatialDensity e t (2*sob d+1) (g v).U base (Y v z) ∂m) ≤ M →
      ∃ U : D → E, CauchyStep e t a y b A period domain slices t₀
        (min Tmax ((v : ℝ)+τ)) data U

omit [CompactSpace Ω] [Nonempty Ω] [TopologicalSpace Ω] in
theorem restart_total
    {g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax}
    (R : RestartData g d K m) {C : ℝ}
    (inner : ∀ (v : Ico t₀ T) z, ∀ α ∈ Cell.spatialWords t (2*sob d+2),
      ‖mixed e α (g v).U (graphMap e a l (g v).φ (X v z))‖ ≤ C) :
    ∃ M : ℝ, C ≤ M ∧ ∀ v, (∫ z,
      spatialDensity e t (2*sob d+1) (g v).U R.base (R.Y v z) ∂m) ≤ M := by
  let W := Cell.spatialWords t (2*sob d+2)
  let B := (W.card : ℝ) * (C+R.L)^2
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  refine ⟨max C (R.L*B+R.L),le_max_left _ _,?_⟩
  intro v
  have point (z : Z) (hz : z ∈ R.center v) :
      spatialDensity e t (2*sob d+1) (g v).U R.base (R.Y v z) ≤ B := by
    obtain ⟨p,hp⟩ := R.cover v z hz
    have hu (α) (hα : α ∈ W) : ‖mixed e α (g v).U (R.Y v z)‖ ≤ C := by
      rw [← hp]
      exact inner v p α hα
    have hsum : (∑ _α ∈ W, (C+R.L)^2) = B := by
      unfold B
      rw [Finset.sum_const,nsmul_eq_mul]
    rw [← hsum]
    unfold spatialDensity
    refine Finset.sum_le_sum fun α hα => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hu α hα) (R.profile v z hz α hα))) 2
  have h := setIntegral_mono_on (R.regular v).integrableOn
    ((integrableOn_const (C := B)).2 (Or.inr (R.finite v))) (R.measurable v) point
  rw [setIntegral_const,smul_eq_mul] at h
  rw [← integral_add_compl (R.measurable v) (R.regular v)]
  exact (add_le_add (h.trans (mul_le_mul_of_nonneg_right (R.volume v) hB))
    (R.exterior v)).trans (le_max_right _ _)

/- Restart at one time strictly less than T. Its existence time is
independent of the location of that slice. -/
set_option maxHeartbeats 2500000 in
theorem restart_of_gap
    (g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
    (R : RestartData g d K m) (hT : t₀ < T)
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (hψ : ContDiff ℝ ∞ ψ) (hk : IsCompact K)
    (hta : a ≠ t) (dirs : ∀ i, i ≠ t → i = a ∨ ∃ r, y r = i)
    (hε : ∀ s ∈ Icc t₀ Tmax, ∀ z w, ‖w - r (X s z)‖ ≤ ε → w ∈ K)
    (stop : ∀ v, (g v).stop = ↑v)
    (agree : ∀ v, graphJ (g v).q X v = J v)
    (low : ∀ v, (g v).low d ψ v ≤ ε) :
    (∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico t₀ T, j ≤ leastSpacing J s) → Tmax ≤ T := by
  rintro ⟨j,hj,gap⟩
  have h := ((g ⟨t₀,le_rfl,hT⟩).initial (Classical.arbitrary Ω)).chart.physical
  obtain ⟨C,hC,ctrl⟩ := restart_bounds g R.smooth h.label h.transverse hX hr hψ hk
    hta dirs hε stop agree low hj gap
  obtain ⟨M,hCM,full⟩ := restart_total R (fun v z => (ctrl v z).2.2.2)
  have compact : IsCompact (Prod.fst '' K ∪ R.outer) :=
    (hk.image continuous_fst).union R.compact
  obtain ⟨τ,hτ,step⟩ := R.continue_bounded _ compact R.safe M (hC.trans hCM)
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hT (sub_lt_self T hτ))
  let v : Ico t₀ T := ⟨s,(le_max_left _ _).trans hs.le,hs'⟩
  have state (z) : (g v).U (R.Y v z) ∈ Prod.fst '' K ∪ R.outer := by
    by_cases hz : z ∈ R.center v
    · obtain ⟨p,hp⟩ := R.cover v z hz
      rw [← hp]
      exact Or.inl (ctrl v p).1
    · exact Or.inr (R.away v z hz)
  obtain ⟨U,hU⟩ := step v state (full v)
  have early : (v : ℝ) ≤ Tmax := (stop v).ge.trans (g v).time.2
  have hb := R.maximal _ (v.property.1.trans (le_min early (le_add_of_nonneg_right hτ.le)))
    (min_le_left _ _) U hU
  have late : T < (v : ℝ)+τ := sub_lt_iff_lt_add.mp ((le_max_right _ _).trans_lt hs)
  exact (min_le_iff.mp hb).resolve_right (not_le.mpr late)

end
end Cusp.StripNorm
