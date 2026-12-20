import TerminalThirdPosition
import TerminalPolarization

namespace Cusp.StripNorm
open Set Filter Frame Chain Weights SimpleWave Strip FromGraph
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {n : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {win : ShapeWindow ref}
  {ax : Axes e t a y θ l lo up ref.r}
  {s B T ξ M H : ℝ} {Tᵢ : ℕ → ℝ}
  {g : ∀ i, Ico s (min (Tᵢ i) B) → GraphInterval e t a y b S ax.point
    (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)) l A (f x₀) ax.period s B}
  {F : ℕ → Fin 5 → ℝ → Icc lo up → Q ι E × ℝ}
  {G : Icc s B × Icc lo up → Fin 5 → Q ι E × ℝ} {sub : ℕ → ℕ}

set_option maxHeartbeats 4600000 in
theorem closed_terminal_zero_geometry
    (wave : Datum b A f w x₀) (test : UniformTest b S K M H) (compact : IsCompact K)
    (hsub : StrictMono sub) (ht : ∀ i, s < Tᵢ i) (hts : s < T)
    (hTb : T ≤ B) (hT : Tendsto Tᵢ atTop (𝓝 T)) (hG : Continuous G)
    (hlim : TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop)
    (hF : ∀ i (p : Ico s (min (Tᵢ i) B)) (j : Fin 5) z, F i j p z = terminalPrefixJet (g := g i) j p z)
    (hStop : ∀ i (p : Ico s (min (Tᵢ i) B)), (p:ℝ) ≤ (g i p).stop ∧
      (g i p).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) p ≤ ξ*(ref.c/100))
    (hK : ∀ i (p : Ico s (min (Tᵢ i) B)) z, (g i p).q (ax.point p z) ∈ K)
    (hn : ∀ z, 0 ≤ (G (⟨T,hts.le,hTb⟩,z) 0).1.2.1.1)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ win.tol) (nearTime : |T - Plane.T w x₀| ≤ ξ/100)
    (z : Icc lo up) (zero : (G (⟨T,hts.le,hTb⟩,z) 0).1.2.1.1 = 0) :
    let u := ⟨T,hts.le,hTb⟩
    |z.val ax.k| < win.r ∧
    0 < (G (u,z) 3).2 ∧
    (G (u,z) 1).1.1 = b.R (Normal.Symbols.uk (G (u,z) 0).1) ∧
    b.ℓ (G (u,z) 1).1.1 = 1 := by
  intro u
  obtain ⟨wtime,hw,clock,conv⟩ :=
    uniform_closed_graph_on_fiber_slices hsub ht hTb hT hG hlim hF u ⟨hts,le_rfl⟩
  let g' := fun i => g (sub i) ⟨wtime i,hw i⟩
  let Ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
  let R := fun (s p : ℝ) => deriv ref.ξ p + s*deriv (w ∘ ref.ξ) p
  let J := fun p => (G (u,ax.withLabel z p) 0).1.2.1.1
  let δ := ξ*(ref.c/100)
  have hψ : ContDiff ℝ ∞ Ψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ (wave.smooth.comp ref.smooth)
    ref.smooth (wave.speed.comp ref.smooth)
  have regR (v : ℝ) : ContDiff ℝ ∞ (R v) :=
    (contDiff_infty_iff_deriv.mp ref.smooth).2.add
      (contDiff_const.mul (contDiff_infty_iff_deriv.mp (wave.speed.comp ref.smooth)).2)
  have rEq (v q : ℝ) : (r (ax.labelLine v z q)).2.1.1 = R v q := by
    simp only [r,R,planeState,(ax.labelLine_coord v z q).1,(ax.labelLine_coord v z q).2]
  have rDer (v q : ℝ) : (mixed e [a] r (ax.labelLine v z q)).2.1.1 = deriv (R v) q := by
    have h := ax.labelLine_spacing_deriv hr v z [] q
    change HasDerivAt (fun u => (r (ax.labelLine v z u)).2.1.1) _ q at h
    rw [funext (rEq v)] at h
    exact h.deriv.symm
  have rDer₂ (v q : ℝ) : (mixed e [a,a] r (ax.labelLine v z q)).2.1.1 = deriv (deriv (R v)) q := by
    have h := ax.labelLine_spacing_deriv hr v z [a] q
    rw [funext (rDer v)] at h
    exact h.deriv.symm
  have line (j : ℕ) (hj : j < 5) (p : ℝ) (hp : p ∈ Icc (-ref.r) ref.r) :
      Tendsto (fun i => mixed e (List.replicate j a) (g' i).q (ax.labelLine (wtime i) z p)) atTop
        (𝓝 (G (u,ax.withLabel z p) ⟨j,hj⟩).1) := by
    have h := (ax.tendstoUniformlyOn_labelLine (conv j hj) z).tendsto_at hp
    have hf := (continuous_fst.tendsto _).comp h
    apply hf.congr'
    filter_upwards [] with i
    change (mixed e (List.replicate j a) (join (g' i).q (g' i).φ) (ax.labelLine (wtime i) z p)).1 = _
    rw [join_mixed e (List.replicate j a) ((g' i).initial z).graph ((g' i).initial z).position]
  have base (p : ℝ) : Tendsto (fun i => R (wtime i) p) atTop (𝓝 (R T p)) :=
    tendsto_const_nhds.add (clock.mul_const _)
  have err (p : ℝ) (hp : p ∈ Icc (-ref.r) ref.r) :
      Tendsto (fun i => (g' i).fiberJet (wtime i) z [] p) atTop (𝓝 (J p - R T p)) := by
    have h := ((continuous_snd.fst.fst.tendsto _).comp (line 0 (by decide) p hp)).sub (base p)
    apply h.congr'
    filter_upwards [] with i
    change (((g' i).q (ax.labelLine (wtime i) z p)).2.1.1) - R (wtime i) p = _
    rw [← (g' i).line_value rfl (wtime i) z p]
    exact add_sub_cancel_right _ _
  obtain ⟨tiny,short,loss⟩ := win.admissible ξ hξ0 hξ
  have origin : (0:ℝ) ∈ Icc (-ref.r) ref.r := ⟨neg_nonpos.mpr ref.width.le,ref.width.le⟩
  have close (p) (hp : p ∈ Icc (-ref.r) ref.r) : |J p - R T p| ≤ δ :=
    le_of_tendsto (err p hp).abs (Eventually.of_forall fun i =>
      (g' i).fiberJet_le hψ (hStop (sub i) ⟨wtime i,hw i⟩).2 z [] (by simp) hp)
  have tilt (p) (hp : p ∈ Icc (-ref.r) ref.r) :
      |(J p - R T p) - (J 0 - R T 0)| ≤ δ*|p| :=
    le_of_tendsto ((err p hp).sub (err 0 origin)).abs (Eventually.of_forall fun i =>
      (g' i).line_tilt hψ (hStop (sub i) ⟨wtime i,hw i⟩).2 z hp)
  let a₀ := z.val ax.k
  have zero' : J a₀ = 0 := by simpa only [J,a₀,ax.withLabel_self] using zero
  have inside := (ref.locate win.radius win.lip hξ0 tiny nearTime win.rate close tilt (hn _)
    (ax.label_mem z) zero').1
  have psmall : a₀ ∈ Ioo (-ref.r) ref.r :=
    abs_lt.mp (inside.trans win.small)
  have pclosed : a₀ ∈ Icc (-ref.r) ref.r := Ioo_subset_Icc_self psmall
  have curv : win.m/2 ≤ (G (u,z) 2).1.2.1.1 := by
    have near : ∀ᶠ i in atTop, |wtime i - Plane.T w x₀| < win.r :=
      (clock.sub_const _).abs.eventually (gt_mem_nhds (nearTime.trans_lt short))
    have h := (continuous_snd.fst.fst.tendsto _).comp (line 2 (by decide) a₀ pclosed)
    rw [show ax.withLabel z a₀ = z from ax.withLabel_self z] at h
    apply ge_of_tendsto h
    filter_upwards [near] with i hi
    have bd := ((g' i).fiberJet_le hψ (hStop (sub i) ⟨wtime i,hw i⟩).2 z [a,a] (by simp) pclosed).trans loss
    rw [(g' i).fiberJet_sub,rDer₂] at bd
    have sharp := (win.convex (wtime i) hi a₀ inside.le).1
    change win.m/2 ≤ (mixed e [a,a] (g' i).q (ax.labelLine (wtime i) z a₀)).2.1.1
    linarith only [(abs_le.mp bd).1,sharp]
  obtain ⟨dd,sp⟩ := closed_graph_fiber_derivatives hsub ht hTb hT hG hlim hF
    (fun i p => (hStop i p).1) u ⟨hts,le_rfl⟩ z
  have eq₃ := Cusp.TerminalUpgrade.third_position_eq_spacing_second isOpen_Ioo dd
    (fun p hp => sp p (Ioo_subset_Icc_self hp)) a₀ psmall
  rw [show ax.withLabel z a₀ = z from ax.withLabel_self z] at eq₃
  refine ⟨inside,(half_pos win.lower).trans_le (eq₃.symm ▸ curv),?_⟩
  have qlim : Tendsto (fun i => (g' i).q (ax.point (wtime i) z)) atTop (𝓝 (G (u,z) 0).1) := by
    simpa only [a₀,ax.withLabel_self, ← ax.point_withLabel _ z pclosed] using line 0 (by decide) a₀ pclosed
  have mem : (G (u,z) 0).1 ∈ K :=
    compact.isClosed.mem_of_tendsto qlim (Eventually.of_forall fun i => hK (sub i) ⟨wtime i,hw i⟩ z)
  have polar := (test.regular _ mem).R.continuousAt
  have dlim := (continuous_fst.tendsto _).comp (line 1 (by decide) a₀ pclosed)
  change Tendsto (fun i => (mixed e [a] (g' i).q (ax.labelLine (wtime i) z a₀)).1) atTop
    (𝓝 (G (u,ax.withLabel z a₀) 1).1.1) at dlim
  have hpoint (t : ℝ) : ax.labelLine t z a₀ = ax.point t z := by
    rw [← ax.point_withLabel t z pclosed,ax.withLabel_self]
  simp only [hpoint,ax.withLabel_self] at dlim
  rw [show ax.withLabel z a₀ = z from ax.withLabel_self z] at dlim
  have regular_state (i : ℕ) :
      (mixed e [a] (g' i).q (ax.point (wtime i) z)).1 =
        b.R (Normal.Symbols.uk ((g' i).q (ax.point (wtime i) z))) +
          ((g' i).q (ax.point (wtime i) z)).2.1.1 • ((g' i).q (ax.point (wtime i) z)).2.2.1 := by
    let x := ax.point (wtime i) z
    have hg' := (g' i).initial z
    have data := (g' i).eqn (wtime i) ⟨(hw i).1,(hStop (sub i) ⟨wtime i,hw i⟩).1⟩ z
    have ep := data.chart.state_a.eq_of_nhds
    change mixed e [a] (fun z => ((g' i).q z).1) x =
      b.R (Normal.Symbols.uk ((g' i).q x)) + (((g' i).q x).2.1.1) • ((g' i).q x).2.2.1 at ep
    change (mixed e [a] (g' i).q x).1 =
      b.R (Normal.Symbols.uk ((g' i).q x)) + (((g' i).q x).2.1.1) • ((g' i).q x).2.2.1
    rw [← ep]
    change (fderiv ℝ (g' i).q x (e a)).1 = fderiv ℝ (fun z => ((g' i).q z).1) x (e a)
    rw [(hg'.graph.differentiable (by simp) x).hasFDerivAt.fst.fderiv]
    rfl
  refine ⟨Cusp.TerminalUpgrade.terminal_polarization qlim dlim polar zero
    (Eventually.of_forall regular_state),?_⟩
  have normalized (i : ℕ) :
      b.ℓ (mixed e [a] (g' i).q (ax.point (wtime i) z)).1 = 1 := by
    have data := (g' i).eqn (wtime i) ⟨(hw i).1,(hStop (sub i) ⟨wtime i,hw i⟩).1⟩ z
    rw [regular_state i,map_add,map_smul,data.chart.normalized.self_of_nhds,
      (data.chart.fixed data.graph data.positive.ne').self_of_nhds,smul_zero,add_zero]
  exact tendsto_nhds_unique ((b.ℓ.continuous.tendsto _).comp dlim)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (normalized i).symm))

end Cusp.StripNorm
#print axioms Cusp.StripNorm.closed_terminal_zero_geometry
