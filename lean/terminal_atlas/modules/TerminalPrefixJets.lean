import TerminalFiberGraphJets
import PositionLimit

open Set Filter
open scoped Topology ContDiff

namespace Cusp.StripNorm

open Frame Chain Weights SimpleWave Strip

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax R : ℝ} {n : ℕ} {lo up : Point n} {ax : Axes e t a y θ l lo up R}
  {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
  {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}

/-- Positional smooth extensions can differ outside their prefixes. Their
longitudinal jets nevertheless agree on the common terminal time slice. -/
theorem Realizes.agree_longitudinal_position_jets (ok : ∀ v, Realizes (h v) (g v))
    (same : SameFibers h) (v w : Ico t₀ (min T Tmax)) (hw : (w : ℝ) ≤ v)
    (j : ℕ) (z : Icc lo up) :
    mixed e (List.replicate j a) (g v).φ (ax.point w z) =
      mixed e (List.replicate j a) (g w).φ (ax.point w z) := by
  let F (i : Ico t₀ (min T Tmax)) (k : ℕ) (p : ℝ) :=
    mixed e (List.replicate k a) (g i).φ (ax.labelLine w z p)
  have hr : 0 < R := by linarith only [ax.positive, ax.narrow]
  have smooth (i) := ((g i).initial z).position
  have hi : ∀ k : ℕ, EqOn (F v k) (F w k) (Ioo (-R) R) := by
    intro k
    induction k with
    | zero =>
        intro p hp
        simpa only [F, List.replicate_zero, ax.point_withLabel _ z (Ioo_subset_Icc_self hp)]
          using (Realizes.agree ok same v w hw (ax.withLabel z p)).1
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

/-- On any one prefix, the unweighted bound controls the time modulus of
the longitudinal position jets. The time derivative is counted in the jet. -/
theorem GraphInterval.position_jet_modulus (v : Ico t₀ (min T Tmax))
    (hψ : ContDiff ℝ ∞ ψ) {u : ℝ} (hu : u ∈ Icc t₀ (v : ℝ))
    (low : ∀ s ∈ Icc t₀ (v : ℝ), (g v).low (n+1) ψ s ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) (z : Icc lo up) :
    ‖mixed e (List.replicate j a) ((g v).φ-ψ) (ax.point v z) -
      mixed e (List.replicate j a) ((g v).φ-ψ) (ax.point u z)‖ ≤ δ*((v : ℝ)-u) := by
  rcases hu.2.eq_or_lt with he | hlt
  · simp [he]
  let w := List.replicate j a
  let P := fun s : ℝ => mixed e w ((g v).φ-ψ) (ax.point s z)
  let Q := fun s : ℝ => mixed e (t::w) ((g v).φ-ψ) (ax.point s z)
  have hs : ContDiff ℝ ∞ ((g v).φ-ψ) := ((g v).initial z).position.sub hψ
  have hd (s : ℝ) : HasDerivAt P (Q s) s := by
    have hD := ((contDiff_infty_iff_fderiv.mp (Composition.smooth e w hs)).1
      (ax.point s z)).hasFDerivAt.comp_hasDerivAt s (ax.velocity z s)
    change HasDerivAt P (directional e t (mixed e w ((g v).φ-ψ)) (ax.point s z)) s at hD
    rw [ValueRate.commute e t w hs, ← mixed_cons] at hD
    exact hD
  obtain ⟨s,hss,hstep⟩ := Cusp.FromGraph.branch_secant (p := P) (dp := Q) (m := u) (M := (v : ℝ))
    (fun s _ => hd s) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  letI := ax.nonempty
  have hb := (envelope_le (n+1) e (join_smooth (((g v).initial z).graph.sub
      ((g v).initial z).ref) hs) ax.continuous).mp (low s ⟨hu.1.trans hss.1,hss.2⟩)
  have hl : (t :: w).length < 7 * sob (n+1) := by simpa only [List.length_cons, List.length_replicate, w] using hj
  specialize hb (t::w) hl z
  rw [join_mixed e _ (((g v).initial z).graph.sub ((g v).initial z).ref) hs] at hb
  have hQ : |Q s| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans hb
  change ‖P v-P u‖ ≤ _
  rw [Real.norm_eq_abs,hstep,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact mul_le_mul_of_nonneg_right hQ (sub_nonneg.mpr hu.2)

/-- Uniform terminal limits of the actual longitudinal position jets of a
smooth prefix family. Only the existing unweighted envelope is needed. -/
theorem Realizes.longitudinal_position_jet_limit
    (ok : ∀ v, Realizes (h v) (g v)) (same : SameFibers h)
    (hT : t₀ < T) (late : T < Tmax) (hψ : ContDiff ℝ ∞ ψ)
    (low : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), (g v).low (n+1) ψ s ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) :
    ∃ P : Icc lo up → ℝ, Continuous P ∧ TendstoUniformly
      (fun (v : Ico t₀ (min T Tmax)) z => mixed e (List.replicate j a) (g v).φ (ax.point v z))
      P atTop := by
  classical
  let w := List.replicate j a
  let F : ℝ → Icc lo up → ℝ := fun s =>
    if hs : s ∈ Ico t₀ (min T Tmax) then
      fun z => mixed e w (g ⟨s,hs⟩).φ (ax.point s z)
    else 0
  have prefixEq (v : Ico t₀ (min T Tmax)) (s : ℝ) (hs : s ∈ Icc t₀ (v : ℝ))
      (z : Icc lo up) :
      F s z = mixed e w (g v).φ (ax.point s z) := by
    have hp : s ∈ Ico t₀ (min T Tmax) := ⟨hs.1,hs.2.trans_lt v.property.2⟩
    simp only [F, dif_pos hp]
    exact (Realizes.agree_longitudinal_position_jets ok same v ⟨s,hp⟩ hs.2 j z).symm
  let Dψ := fun (s : ℝ) (z : Icc lo up) => mixed e (t::w) ψ (ax.point s z)
  have db : Continuous (Function.uncurry Dψ) :=
    (Composition.smooth e _ hψ).continuous.comp ax.continuous
  obtain ⟨B,bnd⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Icc lo up)))).exists_bound_of_continuousOn
    (db.continuousOn : ContinuousOn (Function.uncurry Dψ) (Icc t₀ T ×ˢ univ))
  have mψ (u v : ℝ) (hv : v ∈ Icc t₀ T) (hu : u ∈ Icc t₀ v) (z : Icc lo up) :
      ‖mixed e w ψ (ax.point v z) - mixed e w ψ (ax.point u z)‖ ≤ B*(v-u) := by
    rcases hu.2.eq_or_lt with he | hlt
    · simp [he]
    let fψ := fun s => mixed e w ψ (ax.point s z)
    have hd (s : ℝ) : HasDerivAt fψ (Dψ s z) s := by
      have hD := ((contDiff_infty_iff_fderiv.mp (Composition.smooth e w hψ)).1
        (ax.point s z)).hasFDerivAt.comp_hasDerivAt s (ax.velocity z s)
      change HasDerivAt fψ (directional e t (mixed e w ψ) (ax.point s z)) s at hD
      rw [ValueRate.commute e t w hψ,←mixed_cons] at hD
      exact hD
    obtain ⟨s,hss,hs⟩ := Cusp.FromGraph.branch_secant (p := fψ) (dp := fun x => Dψ x z)
      (m := u) (M := v) (fun s _ => hd s) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    have hB := bnd (s,z) ⟨⟨hu.1.trans hss.1,hss.2.trans hv.2⟩,mem_univ _⟩
    change ‖fψ v - fψ u‖ ≤ _
    rw [hs, norm_mul, Real.norm_eq_abs (v-u), abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hu.2)
  have hm (v : ℝ) (hv : v ∈ Ico t₀ T) (u : ℝ) (hu : u ∈ Icc t₀ v) (z : Icc lo up) :
      ‖F v z-F u z‖ ≤ (δ+B)*(v-u) := by
    let q : Ico t₀ (min T Tmax) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
    rw [prefixEq q v ⟨hv.1,le_rfl⟩ z,prefixEq q u hu z]
    have hs : ContDiff ℝ ∞ (g q).φ := ((g q).initial z).position
    have hmod := GraphInterval.position_jet_modulus q hψ hu (low q) j hj z
    specialize mψ u v ⟨hv.1,hv.2.le⟩ hu z
    change ‖mixed e w (g q).φ (ax.point v z) - mixed e w (g q).φ (ax.point u z)‖ ≤ _
    have eq (s : ℝ) : mixed e w (g q).φ (ax.point s z) =
        mixed e w ((g q).φ-ψ) (ax.point s z) + mixed e w ψ (ax.point s z) := by
      rw [mixed_sub e w hs hψ]
      simp only [Pi.sub_apply, sub_add_cancel]
    rw [eq v,eq u,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hmod mψ)
  obtain ⟨P,hP,_⟩ := uniform_trace («ω» := fun x => (δ+B)*x) (F := F) hT
    (continuous_const.mul continuous_id) (mul_zero _) hm
  have hcont : Continuous P := by
    apply hP.continuous
    filter_upwards [Ico_mem_nhdsLT hT] with v hv
    let q : Ico t₀ (min T Tmax) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
    rw [show F v = fun z => mixed e w (g q).φ (ax.point v z) from
      funext (prefixEq q v ⟨hv.1,le_rfl⟩)]
    letI := ax.nonempty
    have hs := ((g q).initial (Classical.arbitrary (Icc lo up))).position
    exact (Composition.smooth e _ hs).continuous.comp (ax.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨P,hcont,?_⟩
  have eq (v : Ico t₀ (min T Tmax)) (z : Icc lo up) :
      F v z = mixed e (List.replicate j a) (g v).φ (ax.point v z) :=
    prefixEq v v ⟨v.property.1,le_rfl⟩ z
  rw [Metric.tendstoUniformly_iff] at hP ⊢
  intro ε hε
  filter_upwards [(contact_approach hT late).eventually (hP ε hε)] with v hv z
  rw [← eq v z]
  exact hv z

open Asymptotics in
/-- Smooth solutions with the existing prefix conclusion already admit the
exact cubic terminal position expansion at every zero label. -/
theorem Realizes.longitudinal_exact_terminal_position
    {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
    {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v)) (same : SameFibers h)
    (hT : t₀ < T) (late : T < Tmax) (hψ : ContDiff ℝ ∞ ψ)
    [NeBot (atTop : Filter (Ico t₀ (min T Tmax)))]
    (low : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), (g v).low (n+1) ψ s ≤ δ)
    {J : ℝ → Icc lo up → ℝ}
    (spacing : ∀ v : Ico t₀ (min T Tmax), graphJ (g v).q ax.point v = J v)
    (win : ShapeWindow ref) {ξ : ℝ} {G P : Icc lo up → ℝ}
    (hshape : Longitudinal ax win ξ G P)
    (hG : TendstoUniformly J G (𝓝[<] T))
    (hP : TendstoUniformly (fun (v : Ico t₀ (min T Tmax)) z => (g v).φ (ax.point v z)) P atTop) :
    ∃ Q3 : Icc lo up → ℝ, Continuous Q3 ∧ ∀ z, G z = 0 →
      let u := z.val ax.k
      2*(win.m/2/2) ≤ Q3 z ∧ 0 < Q3 z ∧
      (fun x => P (ax.withLabel z x) - P z - (Q3 z/6)*(x-u)^3) =O[𝓝 u]
        (fun x => (x-u)^4) := by
  classical
  have trace (j : ℕ) (hj : j ≤ 4) := Realizes.longitudinal_position_jet_limit ok same hT late hψ low j
    (show j+1 < 7 * sob (n+1) by unfold sob; omega)
  let Q (j : ℕ) : Icc lo up → ℝ := if hj : j ≤ 4 then Classical.choose (trace j hj) else 0
  have hQ (j : ℕ) (hj : j ≤ 4) : Continuous (Q j) ∧ TendstoUniformly
      (fun (v : Ico t₀ (min T Tmax)) z => mixed e (List.replicate j a) (g v).φ (ax.point v z)) (Q j) atTop := by
    rw [show Q j = Classical.choose (trace j hj) from dif_pos hj]
    exact Classical.choose_spec (trace j hj)
  have q0 : Q 0 = P := by
    funext z
    exact tendsto_nhds_unique ((hQ 0 (by decide)).2.tendsto_at z) (hP.tendsto_at z)
  have q1 : Q 1 = G := by
    funext z
    apply tendsto_nhds_unique ((hQ 1 (by decide)).2.tendsto_at z)
    have hg := (hG.tendsto_at z).comp (contact_approach hT late)
    have eq (v : Ico t₀ (min T Tmax)) : mixed e [a] (g v).φ (ax.point v z) = J v z := by
      rw [← spacing v]
      exact ((g v).eqn v ⟨v.property.1,(ok v).stop.ge⟩ z).chart.phi_a.eq_of_nhds
    convert hg using 1
    funext v
    exact eq v
  refine ⟨Q 3,(hQ 3 (by decide)).1,?_⟩
  intro z hz
  let V := fun j x => Q j (ax.withLabel z x)
  have inc : Ioo (-win.r) win.r ⊆ Ioo (-ref.r) ref.r :=
    Ioo_subset_Ioo (neg_le_neg win.small.le) win.small.le
  have hderiv (j) (hj : j < 4) (x) (hx : x ∈ Ioo (-win.r) win.r) :
      HasDerivAt (V j) (V (j+1) x) x :=
    ax.terminal_labelLine_jets (m := 4)
      (Eventually.of_forall (fun v => ((g v).initial z).position))
      (fun k hk => (hQ k hk).2) z j hj x (inc hx)
  have hcont (j) (hj : j ≤ 4) : ContinuousOn (V j) (Ioo (-win.r) win.r) := by
    apply ((ax.tendstoUniformlyOn_labelLine (hQ j hj).2 z).mono
      (inc.trans Ioo_subset_Icc_self)).continuousOn
    exact Eventually.of_forall (fun v =>
      ((Composition.smooth e _ ((g v).initial z).position).continuous.comp
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))).continuousOn)
  have pos := Longitudinal.position_cubic_at_zero (E := E) (ref := ref) (ax := ax) (win := win) (z := z) (Q := V) hshape hz hcont hderiv
    (fun x _ => congrFun q0 _) (fun x _ => congrFun q1 _)
  simpa only [V,ax.withLabel_self] using pos

end Cusp.StripNorm
#print axioms Cusp.StripNorm.Realizes.agree_longitudinal_position_jets
#print axioms Cusp.StripNorm.GraphInterval.position_jet_modulus
#print axioms Cusp.StripNorm.Realizes.longitudinal_position_jet_limit
#print axioms Cusp.StripNorm.Realizes.longitudinal_exact_terminal_position
