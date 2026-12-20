import TerminalPrefixJets
import FieldLabels

open Set Filter
open scoped Topology ContDiff

namespace Cusp.StripNorm

open Frame Chain Weights SimpleWave Strip FromGraph

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax R : ℝ} {n : ℕ} {lo up : Point n} {ax : Axes e t a y θ l lo up R}
  {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
  {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}

theorem Realizes.agree_graph_value (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) {field : D → E}
    (actual : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → (g v).U =ᶠ[𝓝 x] field)
    (v w : Ico t₀ (min T Tmax)) (hw : (w : ℝ) ≤ v) (z : Icc lo up) :
    (g v).q (ax.point w z) = (g w).q (ax.point w z) := by
  let p := ax.point w z
  let Y := graphMap e a l (g w).φ p
  have hφ : (g v).φ p = (g w).φ p := (Realizes.agree ok same v w hw z).1
  have hY : graphMap e a l (g v).φ p = Y := by
    dsimp only [Y, graphMap]
    rw [hφ]
  have ty : θ Y = (w : ℝ) := (ax.labelLine_coord w z ((g w).φ p)).1
  have a₁ : (w : ℝ) ∈ Icc t₀ (g v).stop := ⟨w.property.1,hw.trans (ok v).stop.ge⟩
  have a₂ : (w : ℝ) ∈ Icc t₀ (g w).stop := ⟨w.property.1,(ok w).stop.ge⟩
  have sv : ContDiff ℝ ∞ (g v).U := (ok v).physical.symm ▸ (h v).bracket.smooth
  have sw : ContDiff ℝ ∞ (g w).U := (ok w).physical.symm ▸ (h w).bracket.smooth
  have vformula := ((g v).eqn w a₁ z).chart.entry_recover ((g v).eqn w a₁ z).position sv
  have wformula := ((g w).eqn w a₂ z).chart.entry_recover ((g w).eqn w a₂ z).position sw
  have germ := (actual v Y (by rw [ty]; exact ⟨w.property.1,hw⟩)).trans
    (actual w Y (by rw [ty]; exact ⟨w.property.1,le_rfl⟩)).symm
  have jet : physicalJet e (g v).U Y = physicalJet e (g w).U Y :=
    Prod.ext germ.eq_of_nhds (funext fun j => (Germ.mixed_eventuallyEq e [j] germ).eq_of_nhds)
  change (g v).q p = (g w).q p
  rw [vformula.eq_of_nhds,wformula.eq_of_nhds]
  change recover a y b (physicalJet e (g v).U (graphMap e a l (g v).φ p)) =
    recover a y b (physicalJet e (g w).U Y)
  rw [hY,jet]

/-- The entire graph state Q is compatible on prefix overlaps, and so are
all its longitudinal jets. Only first physical derivatives are used to
identify Q at regular slices; higher jets are then identified in labels. -/
theorem Realizes.agree_longitudinal_graph_jets (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) {field : D → E}
    (actual : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → (g v).U =ᶠ[𝓝 x] field)
    (v w : Ico t₀ (min T Tmax)) (hw : (w : ℝ) ≤ v)
    (j : ℕ) (z : Icc lo up) :
    mixed e (List.replicate j a) (g v).q (ax.point w z) =
      mixed e (List.replicate j a) (g w).q (ax.point w z) := by
  let F (i : Ico t₀ (min T Tmax)) (k : ℕ) (p : ℝ) :=
    mixed e (List.replicate k a) (g i).q (ax.labelLine w z p)
  have hr : 0 < R := by linarith only [ax.positive, ax.narrow]
  have smooth (i) := ((g i).initial z).graph
  have hi : ∀ k : ℕ, EqOn (F v k) (F w k) (Ioo (-R) R) := by
    intro k
    induction k with
    | zero =>
        intro p hp
        simpa only [F, List.replicate_zero, ax.point_withLabel _ z (Ioo_subset_Icc_self hp)]
          using Realizes.agree_graph_value ok same actual v w hw (ax.withLabel z p)
    | succ k ih =>
        intro p hp
        have he : F v k =ᶠ[𝓝 p] F w k := ih.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp)
        have hv : HasDerivAt (F v k) (F v (k+1) p) p := by
          simpa only [F, List.replicate_succ] using
            ax.labelLine_mixed_jet_deriv (smooth v) w z (List.replicate k a) p
        have hw' : HasDerivAt (F w k) (F w (k+1) p) p := by
          simpa only [F, List.replicate_succ] using
            ax.labelLine_mixed_jet_deriv (smooth w) w z (List.replicate k a) p
        exact (hv.congr_of_eventuallyEq he.symm).unique hw'
  have cont (i) : Continuous (F i j) :=
    (Composition.smooth e _ (smooth i)).continuous.comp
      ((continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)))
  have he := (hi j).closure (cont v) (cont w)
  rw [closure_Ioo (by linarith : -R ≠ R)] at he
  have hpoint : ax.labelLine w z (z.val ax.k) = ax.point w z := by
    rw [← ax.point_withLabel _ z (ax.label_mem z), ax.withLabel_self]
  simpa only [F,hpoint] using
    (show F v j (z.val ax.k) = F w j (z.val ax.k) from he (ax.label_mem z))

variable [Fintype κ] [DecidableEq κ] {ψ : D → ℝ} {δ : ℝ}

/-- The unweighted low-order envelope controls the time modulus on any
subinterval of a regular prefix, jointly for position and full Q. -/
theorem GraphInterval.longitudinal_graph_jet_modulus (p : Ico t₀ (min T Tmax))
    (hψ : ContDiff ℝ ∞ ψ) {u v : ℝ} (hv : v ∈ Icc t₀ (p : ℝ)) (hu : u ∈ Icc t₀ v)
    (low : ∀ s ∈ Icc t₀ (p : ℝ), (g p).low (n+1) ψ s ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) (z : Icc lo up) :
    let H := join ((g p).q-r) ((g p).φ-ψ)
    ‖mixed e (List.replicate j a) H (ax.point v z) -
      mixed e (List.replicate j a) H (ax.point u z)‖ ≤ δ*(v-u) := by
  intro H
  let w := List.replicate j a
  let F := fun s : ℝ => mixed e w H (ax.point s z)
  let W := fun s : ℝ => mixed e (t::w) H (ax.point s z)
  have hs : ContDiff ℝ ∞ H := join_smooth (((g p).initial z).graph.sub ((g p).initial z).ref)
    (((g p).initial z).position.sub hψ)
  have hd (s : ℝ) : HasDerivAt F (W s) s := by
    have hD := ((contDiff_infty_iff_fderiv.mp (Composition.smooth e w hs)).1
      (ax.point s z)).hasFDerivAt.comp_hasDerivAt s (ax.velocity z s)
    change HasDerivAt F (directional e t (mixed e w H) (ax.point s z)) s at hD
    rw [ValueRate.commute e t w hs, ← mixed_cons] at hD
    exact hD
  letI := ax.nonempty
  have bound (s : ℝ) (ht : s ∈ Ico u v) : ‖W s‖ ≤ δ := by
    have hb := (envelope_le (n+1) e hs ax.continuous).mp
      (low s ⟨hu.1.trans ht.1,ht.2.le.trans hv.2⟩)
    have hj' : (t :: w).length < 7 * sob (n+1) := by
      simpa only [List.length_cons, List.length_replicate,w] using hj
    exact hb (t::w) hj' z
  exact norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt) bound v
    (right_mem_Icc.mpr hu.2)

/-- Full graph jets at each real time, defined using the endpoint of the
actual prefix at that time. Their values outside the open evolution are
irrelevant to the passage to terminal time. -/
noncomputable def terminalPrefixJet (j : ℕ) (s : ℝ) (z : Icc lo up) : Q ι E × ℝ :=
  if hs : s ∈ Ico t₀ (min T Tmax) then
    mixed e (List.replicate j a) (join (g ⟨s,hs⟩).q (g ⟨s,hs⟩).φ) (ax.point s z)
  else 0

omit [Fintype κ] [DecidableEq κ] in
theorem Realizes.terminalPrefixJet_agrees (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) {field : D → E}
    (actual : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → (g v).U =ᶠ[𝓝 x] field)
    (p : Ico t₀ (min T Tmax)) {s : ℝ} (hs : s ∈ Icc t₀ (p : ℝ))
    (j : ℕ) (z : Icc lo up) :
    terminalPrefixJet (g := g) j s z =
      mixed e (List.replicate j a) (join (g p).q (g p).φ) (ax.point s z) := by
  have hp : s ∈ Ico t₀ (min T Tmax) := ⟨hs.1,hs.2.trans_lt p.property.2⟩
  let q : Ico t₀ (min T Tmax) := ⟨s,hp⟩
  simp only [terminalPrefixJet, dif_pos hp]
  change mixed e _ (join (g q).q (g q).φ) (ax.point s z) = _
  rw [join_mixed e _ ((g q).initial z).graph ((g q).initial z).position,
    join_mixed e _ ((g p).initial z).graph ((g p).initial z).position]
  exact Prod.ext
    (Realizes.agree_longitudinal_graph_jets ok same actual p q hs.2 j z).symm
    (Realizes.agree_longitudinal_position_jets ok same p q hs.2 j z).symm

/-- Arbitrary-time modulus uniform in the smooth solution family. B is any
fixed bound for the reference derivative on the indicated time-label box. -/
theorem Realizes.terminalPrefixJet_time_modulus (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) {field : D → E}
    (actual : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → (g v).U =ᶠ[𝓝 x] field)
    (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (low : ∀ p : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (p : ℝ), (g p).low (n+1) ψ s ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) {B : ℝ}
    (hB : ∀ s ∈ Icc t₀ (min T Tmax), ∀ z,
      ‖mixed e (t::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B)
    {u v : ℝ} (hv : v ∈ Ico t₀ (min T Tmax)) (hu : u ∈ Icc t₀ v)
    (z : Icc lo up) :
    ‖terminalPrefixJet (g := g) j v z - terminalPrefixJet (g := g) j u z‖ ≤ (δ+B)*(v-u) := by
  let p : Ico t₀ (min T Tmax) := ⟨v,hv⟩
  let w := List.replicate j a
  let ref := join r ψ
  let H := join ((g p).q-r) ((g p).φ-ψ)
  have hs : ContDiff ℝ ∞ (join (g p).q (g p).φ) :=
    join_smooth ((g p).initial z).graph ((g p).initial z).position
  have hr' : ContDiff ℝ ∞ ref := join_smooth hr hψ
  have eq : H = join (g p).q (g p).φ - ref := rfl
  have split (s : ℝ) : mixed e w (join (g p).q (g p).φ) (ax.point s z) =
      mixed e w H (ax.point s z) + mixed e w ref (ax.point s z) := by
    rw [eq,mixed_sub e w hs hr']
    simp only [Pi.sub_apply, sub_add_cancel]
  let F := fun s : ℝ => mixed e w ref (ax.point s z)
  let W := fun s : ℝ => mixed e (t::w) ref (ax.point s z)
  have hd (s : ℝ) : HasDerivAt F (W s) s := by
    have hD := ((contDiff_infty_iff_fderiv.mp (Composition.smooth e w hr')).1
      (ax.point s z)).hasFDerivAt.comp_hasDerivAt s (ax.velocity z s)
    change HasDerivAt F (directional e t (mixed e w ref) (ax.point s z)) s at hD
    rw [ValueRate.commute e t w hr',←mixed_cons] at hD
    exact hD
  have br (s : ℝ) (ht : s ∈ Ico u v) : ‖W s‖ ≤ B :=
    hB s ⟨hu.1.trans ht.1,ht.2.le.trans hv.2.le⟩ z
  have hmod := GraphInterval.longitudinal_graph_jet_modulus p hψ ⟨hv.1,le_rfl⟩ hu (low p) j hj z
  have href := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) br v (right_mem_Icc.mpr hu.2)
  rw [Realizes.terminalPrefixJet_agrees ok same actual p ⟨hv.1,le_rfl⟩ j z,
    Realizes.terminalPrefixJet_agrees ok same actual p hu j z]
  change ‖mixed e w (join (g p).q (g p).φ) (ax.point v z) -
      mixed e w (join (g p).q (g p).φ) (ax.point u z)‖ ≤ _
  rw [split v,split u,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hmod href)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A bound for the reference contribution is independent of all the
smooth approximating solutions and their terminal times. -/
theorem reference_graph_jet_bound (j : ℕ) (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (s₀ s₁ : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc s₀ s₁, ∀ z : Icc lo up,
      ‖mixed e (t::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B := by
  let F := fun p : ℝ × Icc lo up =>
    mixed e (t::List.replicate j a) (join r ψ) (ax.point p.1 p.2)
  have hc : Continuous F := (Composition.smooth e _ (join_smooth hr hψ)).continuous.comp ax.continuous
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Icc lo up)))).exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn F (Icc s₀ s₁ ×ˢ univ))
  exact ⟨B,fun s hs z => hB (s,z) ⟨hs,mem_univ _⟩⟩

variable [CompleteSpace E]

/-- Joint terminal graph/position jet limit under the actual prefix
interface, with a uniform Lipschitz modulus all the way to terminal time. -/
theorem Realizes.terminalPrefixJet_limit (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) {field : D → E}
    (actual : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → (g v).U =ᶠ[𝓝 x] field)
    (hT : t₀ < T) (late : T < Tmax) (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (low : ∀ p : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (p : ℝ), (g p).low (n+1) ψ s ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) {B : ℝ}
    (hB : ∀ s ∈ Icc t₀ (min T Tmax), ∀ z,
      ‖mixed e (t::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B) :
    ∃ P : Icc lo up → Q ι E × ℝ, Continuous P ∧ TendstoUniformly (terminalPrefixJet (g := g) j) P (𝓝[<] T) ∧
      ∀ s ∈ Ico t₀ T, ∀ z, ‖P z-terminalPrefixJet (g := g) j s z‖ ≤ (δ+B)*(T-s) := by
  have hm (v : ℝ) (hv : v ∈ Ico t₀ T) (u : ℝ) (hu : u ∈ Icc t₀ v) (z : Icc lo up) :=
    Realizes.terminalPrefixJet_time_modulus ok same actual hr hψ low j hj hB
      (show v ∈ Ico t₀ (min T Tmax) from ⟨hv.1,lt_min hv.2 (hv.2.trans late)⟩) hu z
  obtain ⟨P,hP,he⟩ := uniform_trace («ω» := fun s => (δ+B)*s) (F := terminalPrefixJet (g:=g) j) hT
    (continuous_const.mul continuous_id) (mul_zero _) hm
  refine ⟨P, hP.continuous ?_, hP, he⟩
  filter_upwards [Ico_mem_nhdsLT hT] with v hv
  let p : Ico t₀ (min T Tmax) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
  rw [show terminalPrefixJet (g := g) j v = fun z =>
    mixed e (List.replicate j a) (join (g p).q (g p).φ) (ax.point v z) from
    funext (Realizes.terminalPrefixJet_agrees ok same actual p ⟨hv.1,le_rfl⟩ j)]
  letI := ax.nonempty
  let z₀ := Classical.arbitrary (Icc lo up)
  have hs := join_smooth ((g p).initial z₀).graph ((g p).initial z₀).position
  exact (Composition.smooth e _ hs).continuous.comp (ax.continuous.comp (continuous_const.prodMk continuous_id))

end Cusp.StripNorm
#print axioms Cusp.StripNorm.Realizes.agree_graph_value
#print axioms Cusp.StripNorm.Realizes.agree_longitudinal_graph_jets
#print axioms Cusp.StripNorm.GraphInterval.longitudinal_graph_jet_modulus
#print axioms Cusp.StripNorm.Realizes.terminalPrefixJet_agrees
#print axioms Cusp.StripNorm.Realizes.terminalPrefixJet_time_modulus
#print axioms Cusp.StripNorm.reference_graph_jet_bound
#print axioms Cusp.StripNorm.Realizes.terminalPrefixJet_limit
