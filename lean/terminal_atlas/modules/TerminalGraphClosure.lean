import TerminalGraphActualFamily
import TerminalJetFamilyCompact
import TerminalExteriorJet

namespace Cusp.StripNorm
open Set Filter Frame Chain Weights SimpleWave Strip FromGraph
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {n : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
  {win : ShapeWindow ref} {N : ℕ} {τ ξ ρ T : ℝ} {Tᵢ : ℕ → ℝ}
  {field : ℕ → D → E}

set_option maxHeartbeats 3500000 in
theorem smooth_approximation_closed_graph
    (wave : Datum b A f w x₀) (res : ∀ i, SmoothResult ax win S A N (field i) τ (Tᵢ i) ξ ρ)
    (hs : 0 < Plane.T w x₀-τ) (ht : ∀ i, Plane.T w x₀-τ < Tᵢ i)
    (hT : Tendsto Tᵢ atTop (𝓝 T))
    (hTs : Plane.T w x₀-τ < T) (hTb : T ≤ Plane.T w x₀+τ) :
    let s := Plane.T w x₀-τ
    let B := Plane.T w x₀+τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let I := fun i => Ico s (min (Tᵢ i) B)
    ∃ (g : ∀ i, I i → GraphInterval e t a y b S ax.point r l A (f x₀) ax.period s B)
      (F : ℕ → Fin 5 → ℝ → Icc lo up → Q ι E × ℝ)
      (sub : ℕ → ℕ) (G : Icc s B × Icc lo up → Fin 5 → Q ι E × ℝ),
      StrictMono sub ∧ Continuous G ∧
      TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop ∧
      (∀ i p j z, F i j (p : I i) z = terminalPrefixJet (g := g i) j p z) ∧
      (∀ i, Tᵢ i < B) ∧
      (∀ i (p : I i), (p:ℝ) ≤ (g i p).stop ∧
        (g i p).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) p ≤ ξ*(ref.c/100)) ∧
      (∀ i (p : I i) z, (g i p).q (ax.point p z) ∈ K) ∧
      (∀ i (p : I i) z, let q := (g i p).q (ax.point p z)
        let X := ax.labelLine p z ((g i p).φ (ax.point p z))
        q = recover a y b (physicalJet e (field i) X) ∧
        ref.c*(Tᵢ i-(p:ℝ)) ≤ q.2.1.1 ∧ 0 < q.2.1.1 ∧
        q.2.1.1 = (b.ℓ (directional e a (field i) X))⁻¹ ∧
        |(g i p).φ (ax.point p z) - ref.track p (z.val ax.k)| ≤ ξ*(ref.c/100)) ∧
      ((∀ z, 0 ≤ (G (⟨T,hTs.le,hTb⟩,z) 0).1.2.1.1) ∧
        ∃ z, (G (⟨T,hTs.le,hTb⟩,z) 0).1.2.1.1 = 0) := by
  classical
  intro s B r I
  let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : CompactSpace (Icc lo up) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hr : ContDiff ℝ ∞ r := planeState_smooth ι l θ (wave.smooth.comp ref.smooth)
    ref.smooth (wave.speed.comp ref.smooth)
  have hψ : ContDiff ℝ ∞ ψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  choose Bt hBt using fun j : Fin 5 => reference_graph_jet_bound (ax := ax) j hr hψ s B
  choose Bx hBx using fun j : Fin 5 => reference_graph_spatial_bound (ax := ax) j hr hψ s B
  choose B₀ hB₀ using fun j : Fin 5 => reference_graph_value_bound (ax := ax) j hr hψ s B
  choose g hStop hgap hK hInv hpos hzero hQ hPos jets using
    fun i => (res i).closed_graph_jets_actual wave hs (ht i)
  have hsize (j : Fin 5) : j.val+1 < 7*sob (n+1) := by
    have hj := j.prop
    simp only [sob]
    omega
  choose F matchF val time space using fun (i : ℕ) (j : Fin 5) =>
    jets i j (hsize j) (Bt j) (Bx j) (B₀ j) (hBt j) (hBx j) (hB₀ j)
  have late (i) : Tᵢ i < B := by
    obtain ⟨_,_,_,h',g',J',_,_,_,_,_,late,_⟩ := res i
    exact late
  obtain ⟨sub,G,hsub,hG,hlim⟩ := Cusp.TerminalUpgrade.compact_jet_family (b := B) Tᵢ F
    (fun i => (ht i).le) val
    (fun i j t u ht hu z => time i j u hu t ht z)
    (fun i j t ht z z' => by
      simpa only [dist_eq_norm] using space i j t ht z' z)
  refine ⟨g,F,sub,G,hsub,hG,hlim,?_,late,hStop,hK,?_,?_⟩
  · intro i p j z
    exact congrFun (matchF i j p ⟨p.prop.1,p.prop.2.trans_le (min_le_left _ _)⟩) z
  · intro i p z
    have lowJ : ref.c*(Tᵢ i-(p:ℝ)) ≤ ((g i p).q (ax.point p z)).2.1.1 := by
      have bd : BddBelow (range (graphJ (g i p).q ax.point p)) := by
        refine ⟨0,?_⟩
        rintro _ ⟨q,rfl⟩
        exact (hpos i p q).le
      exact (hgap i p).trans (csInf_le bd (mem_range_self z))
    have h := hPos i p p ⟨p.prop.1,le_rfl⟩ z
    have idψ : ψ (ax.point p z) = ref.track p (z.val ax.k) := by
      simp only [ψ,planePosition,(ax.at_point p z).1,(ax.at_point p z).2,Reference.track]
    exact ⟨hQ i p p ⟨p.prop.1,le_rfl⟩ z,lowJ,hpos i p z,hInv i p z,idψ ▸ h⟩
  · choose Ji hJi hn hhit hlimJ using hzero
    have atStop (i : ℕ) (z : Icc lo up) : (F i 0 (Tᵢ i) z).1.2.1.1 = Ji i z := by
      haveI : Nonempty (I i) :=
        ⟨⟨s,le_rfl,lt_min (ht i) ((ht i).trans (late i))⟩⟩
      have toward := (contact_approach (ht i) (late i)).mono_right nhdsWithin_le_nhds
      have hp (p : I i) : (p:ℝ) ∈ Icc s (Tᵢ i) :=
        ⟨p.prop.1,(p.prop.2.trans_le (min_le_left _ _)).le⟩
      have hcl : Tendsto (fun p : I i => F i 0 p z) atTop (𝓝 (F i 0 (Tᵢ i) z)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have tb := (toward.sub_const (Tᵢ i)).abs.const_mul (ξ*(ref.c/100)+Bt 0)
        have small := tb.eventually (gt_mem_nhds (show (ξ*(ref.c/100)+Bt 0)*|(Tᵢ i)-(Tᵢ i)| < ε by simpa using hε))
        filter_upwards [small] with p h
        rw [dist_eq_norm]
        exact (time i 0 (Tᵢ i) (right_mem_Icc.mpr (ht i).le) p (hp p) z).trans_lt h
      have hj := ((continuous_snd.fst.fst.comp continuous_fst).tendsto _).comp hcl
      have hj' : Tendsto (fun p : I i => graphJ (g i p).q ax.point p z) atTop
          (𝓝 (F i 0 (Tᵢ i) z).1.2.1.1) := by
        apply hj.congr'
        filter_upwards [] with p
        change (F i 0 p z).1.2.1.1 = graphJ (g i p).q ax.point p z
        rw [congrFun (matchF i 0 p ⟨p.prop.1,p.prop.2.trans_le (min_le_left _ _)⟩) z]
        simp [Function.comp_def,terminalPrefixJet,p.prop,graphJ,join]
        rfl
      exact tendsto_nhds_unique hj' ((hlimJ i).tendsto_at z)
    let Ti : ℕ → Icc s B := fun i => ⟨Tᵢ (sub i),(ht (sub i)).le,(late (sub i)).le⟩
    let TT : Icc s B := ⟨T,hTs.le,hTb⟩
    have htSub : Tendsto Ti atTop (𝓝 TT) :=
      tendsto_subtype_rng.mpr (hT.comp hsub.tendsto_atTop)
    have hm := Cusp.TerminalUpgrade.uniform_moving_slice hG hlim htSub
    have hsmall : TendstoUniformly (fun i => Ji (sub i)) (fun z => (G (TT,z) 0).1.2.1.1) atTop := by
      rw [Metric.tendstoUniformly_iff] at hm ⊢
      intro ε hε
      filter_upwards [hm ε hε] with i hi z
      have h := hi z
      change dist (G (TT,z)) (fun j => F (sub i) j (min (Ti i).val (Tᵢ (sub i))) z) < ε at h
      simp only [Ti,min_self] at h
      have h0 := (dist_pi_lt_iff hε).mp h (0 : Fin 5)
      have h1 := (max_lt_iff.mp (show max _ _ < ε from h0)).1
      have h2 := (max_lt_iff.mp (show max _ _ < ε from h1)).2
      have h3 := (max_lt_iff.mp (show max _ _ < ε from h2)).1
      have h4 := (max_lt_iff.mp (show max _ _ < ε from h3)).1
      simpa only [atStop] using h4
    have hp : Continuous (fun z => (G (TT,z) 0).1.2.1.1) :=
      (((continuous_apply 0).comp (hG.comp (continuous_const.prodMk continuous_id))).fst.snd.fst.fst)
    exact Cusp.TerminalUpgrade.exists_zero_of_uniform_limit hp hsmall
      (fun i => hn (sub i)) (fun i => hhit (sub i))

end Cusp.StripNorm

#print axioms Cusp.StripNorm.smooth_approximation_closed_graph
