import TerminalFiniteClosedGraph
import TerminalFiberGraphJets
import TerminalChartCoverage

namespace Cusp.StripNorm

open Set Filter Frame Chain Weights SimpleWave Strip FromGraph
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {n : ℕ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R} {r : D → Q ι E} {U₀ : E}
  {s B T : ℝ} {Tᵢ : ℕ → ℝ}
  {g : ∀ i, Ico s (min (Tᵢ i) B) → GraphInterval e t a y b S ax.point r l A U₀ ax.period s B}
  {F : ℕ → Fin 5 → ℝ → Icc lo up → Q ι E × ℝ}
  {G : Icc s B × Icc lo up → Fin 5 → Q ι E × ℝ} {sub : ℕ → ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem uniform_closed_graph_on_fiber_slices
    (hsub : StrictMono sub) (ht : ∀ i, s < Tᵢ i)
    (_hTb : T ≤ B) (hT : Tendsto Tᵢ atTop (𝓝 T)) (hG : Continuous G)
    (hlim : TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop)
    (hF : ∀ i (p : Ico s (min (Tᵢ i) B)) (j : Fin 5) z, F i j p z = terminalPrefixJet (g := g i) j p z)
    (u : Icc s B) (hu : u.val ∈ Ioc s T) :
    ∃ (v : ℕ → ℝ) (hv : ∀ i, v i ∈ Ico s (min (Tᵢ (sub i)) B)),
      Tendsto v atTop (𝓝 u.val) ∧
      ∀ j : ℕ, ∀ hj : j < 5,
        TendstoUniformly
          (fun i z => mixed e (List.replicate j a)
            (join (g (sub i) ⟨v i,hv i⟩).q (g (sub i) ⟨v i,hv i⟩).φ)
              (ax.point (v i) z)) (fun z => G (u,z) ⟨j,hj⟩) atTop := by
  letI : CompactSpace (Icc lo up) := isCompact_iff_compactSpace.mp isCompact_Icc
  let v := fun i : ℕ => max s (min u.val (Tᵢ (sub i)) - 1/((i:ℝ)+1))
  have hv (i) : v i ∈ Ico s (min (Tᵢ (sub i)) B) := by
    refine ⟨le_max_left _ _,?_⟩
    have ε : 0 < 1/((i:ℝ)+1) := by positivity
    apply lt_min
    · exact max_lt (ht _) ((sub_lt_self _ ε).trans_le (min_le_right _ _))
    · exact max_lt (hu.1.trans_le u.prop.2) ((sub_lt_self _ ε).trans_le ((min_le_left _ _).trans u.prop.2))
  have hlim0 : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) :
        Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop)
  have lv : Tendsto v atTop (𝓝 u.val) := by
    have hl := ((tendsto_const_nhds (x := u.val)).min (hT.comp hsub.tendsto_atTop)).sub hlim0
    simpa only [v,min_eq_left hu.2,sub_zero,max_eq_right hu.1.le] using (tendsto_const_nhds (x := s)).max hl
  let v' := fun i : ℕ => (⟨v i,(hv i).1,((hv i).2.trans_le (min_le_right _ _)).le⟩ : Icc s B)
  have hV : Tendsto v' atTop (𝓝 u) := tendsto_subtype_rng.mpr lv
  have move := Cusp.TerminalUpgrade.uniform_moving_slice hG hlim hV
  refine ⟨v,hv,lv,fun j hj => ?_⟩
  rw [Metric.tendstoUniformly_iff] at move ⊢
  intro ε hε
  filter_upwards [move ε hε] with i hi z
  have h := (dist_pi_lt_iff hε).mp (hi z) (⟨j,hj⟩ : Fin 5)
  have hEq : F (sub i) ⟨j,hj⟩ (v i) z =
      mixed e (List.replicate j a)
        (join (g (sub i) ⟨v i,hv i⟩).q (g (sub i) ⟨v i,hv i⟩).φ) (ax.point (v i) z) := by
    rw [show F (sub i) ⟨j,hj⟩ (v i) z =
      terminalPrefixJet (g := g (sub i)) j (v i) z from hF (sub i) ⟨v i,hv i⟩ ⟨j,hj⟩ z]
    simp only [terminalPrefixJet,dif_pos (hv i)]
  simpa only [v',min_eq_left ((hv i).2.trans_le (min_le_left _ _)).le,hEq] using h

omit [Fintype κ] [DecidableEq κ] in
theorem closed_graph_fiber_derivatives
    (hsub : StrictMono sub) (ht : ∀ i, s < Tᵢ i)
    (hTb : T ≤ B) (hT : Tendsto Tᵢ atTop (𝓝 T)) (hG : Continuous G)
    (hlim : TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop)
    (hF : ∀ i (p : Ico s (min (Tᵢ i) B)) (j : Fin 5) z, F i j p z = terminalPrefixJet (g := g i) j p z)
    (hStop : ∀ i (p : Ico s (min (Tᵢ i) B)), (p:ℝ) ≤ (g i p).stop)
    (u : Icc s B) (hu : u.val ∈ Ioc s T)
    (z : Icc lo up) :
    (∀ (j : ℕ) (hj : j < 4), ∀ p ∈ Ioo (-R) R,
      HasDerivAt (fun a' => G (u,ax.withLabel z a') ⟨j,by omega⟩)
        (G (u,ax.withLabel z p) ⟨j+1,by omega⟩) p) ∧
    ∀ p ∈ Icc (-R) R, (G (u,ax.withLabel z p) 1).2 = (G (u,ax.withLabel z p) 0).1.2.1.1 := by
  obtain ⟨v,hv,clock,conv⟩ :=
    uniform_closed_graph_on_fiber_slices hsub ht hTb hT hG hlim hF u hu
  let gf := fun i => g (sub i) ⟨v i,hv i⟩
  let G' : ℕ → Icc lo up → Q ι E × ℝ := fun j q => G (u,q) (Fin.ofNat' 5 j)
  have precise (j : ℕ) (hj : j ≤ 4) : Fin.ofNat' 5 j = ⟨j,by omega⟩ := by
    apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have lim' (j : ℕ) (hj : j ≤ 4) :
      TendstoUniformly (fun i z => mixed e (List.replicate j a)
        (join (gf i).q (gf i).φ) (ax.point (v i) z)) (G' j) atTop := by
    simpa only [G',precise j hj] using conv j (by omega)
  constructor
  · have hd := ax.terminal_labelLine_jets
      (F := fun i => join (gf i).q (gf i).φ) (u := v) (G := G') (m := 4)
      (Eventually.of_forall fun i => join_smooth ((gf i).initial z).graph ((gf i).initial z).position)
      lim' z
    intro j hj p hp
    simpa only [G',precise j hj.le,precise (j+1) (by omega)] using hd j hj p hp
  · intro p hp
    let z' := ax.withLabel z p
    have hj := ((continuous_snd.fst.fst.comp continuous_fst).tendsto _).comp
      ((lim' 0 (by decide)).tendsto_at z')
    have hP := (continuous_snd.tendsto _).comp ((lim' 1 (by decide)).tendsto_at z')
    have same : (fun i => (mixed e [a] (join (gf i).q (gf i).φ) (ax.point (v i) z')).2) =
        fun i => ((gf i).q (ax.point (v i) z')).2.1.1 := by
      funext i
      have data := (gf i).eqn (v i) ⟨(hv i).1,hStop (sub i) ⟨v i,hv i⟩⟩ z'
      rw [join_mixed e [a] ((gf i).initial z').graph ((gf i).initial z').position]
      exact data.chart.phi_a.eq_of_nhds
    rw [Function.comp_def] at hP
    have hPi : Tendsto (fun i => ((gf i).q (ax.point (v i) z')).2.1.1) atTop (𝓝 (G (u,z') 1).2) := by
      rw [← same]
      exact hP
    have hJi : Tendsto (fun i => ((gf i).q (ax.point (v i) z')).2.1.1) atTop
        (𝓝 (G (u,z') 0).1.2.1.1) := hj
    exact tendsto_nhds_unique hPi hJi

end Cusp.StripNorm

#print axioms Cusp.StripNorm.closed_graph_fiber_derivatives
