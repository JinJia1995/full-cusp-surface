import TerminalExactLeftTrace
import TerminalZeroGeometry
import TerminalUniformTrace
import TerminalChartCoverage
import Mathlib.Analysis.Calculus.MeanValue

namespace Cusp.StripNorm
open Set Filter Frame Chain Weights SimpleWave Strip FromGraph
open Cusp.TerminalUpgrade
open scoped Topology ContDiff
open Asymptotics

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
  {G : Icc s B × Icc lo up → Fin 5 → Q ι E × ℝ} {sub : ℕ → ℕ} {V : D → E}

set_option maxHeartbeats 4500000 in
theorem closed_chart_left_profiles
    (wave : Datum b A f w x₀) (test : UniformTest b S K M H) (compact : IsCompact K)
    (hsub : StrictMono sub) (ht : ∀ i, s < Tᵢ i) (hts : s < T)
    (hTb : T ≤ B) (hT : Tendsto Tᵢ atTop (𝓝 T)) (hG : Continuous G)
    (hlim : TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop)
    (hF : ∀ i (p : Ico s (min (Tᵢ i) B)) (j : Fin 5) z, F i j p z = terminalPrefixJet (g := g i) j p z)
    (hStop : ∀ i (p : Ico s (min (Tᵢ i) B)), (p:ℝ) ≤ (g i p).stop ∧
      (g i p).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) p ≤ ξ*(ref.c/100))
    (hK : ∀ i (p : Ico s (min (Tᵢ i) B)) z, (g i p).q (ax.point p z) ∈ K)
    (actual : ∀ u : Icc s B, u.val ∈ Ioo s T → ∀ z,
      (G (u,z) 0).1.1 = V (ax.labelLine u z (G (u,z) 0).2))
    (hpos : ∀ u : Icc s B, u.val ∈ Ioo s T → ∀ z, 0 < (G (u,z) 0).1.2.1.1)
    (hn : ∀ z, 0 ≤ (G (⟨T,hts.le,hTb⟩,z) 0).1.2.1.1)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ win.tol) (nearTime : |T - Plane.T w x₀| ≤ ξ/100)
    (z : Icc lo up) (zero : (G (⟨T,hts.le,hTb⟩,z) 0).1.2.1.1 = 0) :
    let u := ⟨T,hts.le,hTb⟩
    let q := (G (u,z) 0).1
    let ϕ := (G (u,z) 0).2
    let c := (G (u,z) 3).2
    0 < c ∧ ∃ trace : ℝ → E,
      (∀ᶠ h in 𝓝 (0:ℝ),
        Tendsto (fun t => V (ax.labelLine t z (ϕ+h))) (𝓝[<] T) (𝓝 (trace h))) ∧
      (fun h => trace h - q.1 -
        signedCbrt h • (signedCbrt (6/c) • b.R (Normal.Symbols.uk q))) =O[𝓝 0]
        (fun h => |h| ^ (2/3 : ℝ)) := by
  intro u q ϕ c
  let I := Ioo (-win.r) win.r
  let a₀ := z.val ax.k
  let gf := fun v : Icc s B => fun p j => G (v,ax.withLabel z p) j
  let P : ℕ → ℝ → ℝ := fun j p => (gf u p (Fin.ofNat' 5 j)).2
  let U : ℕ → ℝ → E := fun j p => (gf u p (Fin.ofNat' 5 j)).1.1
  have hSt := fun i p => (hStop i p).1
  obtain ⟨inside,curv,polar,_⟩ := closed_terminal_zero_geometry wave test compact hsub ht hts hTb hT
    hG hlim hF hStop hK hn hξ0 hξ nearTime z zero
  have ha : a₀ ∈ I := abs_lt.mp inside
  have inc : I ⊆ Icc (-ref.r) ref.r :=
    fun _ h => ⟨(neg_le_neg win.small.le).trans h.1.le,h.2.le.trans win.small.le⟩
  have incl : I ⊆ Ioo (-ref.r) ref.r :=
    fun _ h => ⟨(neg_le_neg win.small.le).trans_lt h.1,h.2.trans_le win.small.le⟩
  have gfx (u : Icc s B) (j : Fin 5) :
      ContinuousOn (fun p => gf u p j) I :=
    (((continuous_apply j).comp hG).comp_continuousOn
      (continuousOn_const.prodMk (ax.continuousOn_withLabel z))).mono inc
  have fi (j : ℕ) (hj : j < 5) : Fin.ofNat' 5 j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
  have hd (v : Icc s B) (hv : v.val ∈ Ioc s T) :=
    closed_graph_fiber_derivatives hsub ht hTb hT hG hlim hF hSt v hv z
  have pderiv (j : ℕ) (hj : j < 4) (p : ℝ) (hp : p ∈ I) :
      HasDerivAt (P j) (P (j+1) p) p := by
    have h := ((hd u ⟨hts,le_rfl⟩).1 j hj p (incl hp)).snd
    simpa only [P,gf,fi j (by omega),fi (j+1) (by omega)] using h
  have uderiv (j : ℕ) (hj : j < 2) (p : ℝ) (hp : p ∈ I) :
      HasDerivAt (U j) (U (j+1) p) p := by
    have h := ((hd u ⟨hts,le_rfl⟩).1 j (by omega) p (incl hp)).fst.fst
    simpa only [U,gf,fi j (by omega),fi (j+1) (by omega)] using h
  let clamp := fun t : ℝ => (⟨max s (min t B),le_max_left _ _,
    max_le (hts.le.trans hTb) (min_le_right _ _)⟩ : Icc s B)
  have clamp_eq (t : Icc s B) : clamp t = t := Subtype.ext
    (by simp only [clamp,min_eq_left t.prop.2,max_eq_right t.prop.1])
  let Fφ : Icc s B × Icc lo up → ℝ := fun p => (G p 0).2
  let FS : Icc s B × Icc lo up → E := fun p => (G p 0).1.1
  have hφ : Continuous Fφ := ((continuous_apply 0).comp hG).snd
  have hS : Continuous FS := ((continuous_apply 0).comp hG).fst.fst
  letI : CompactSpace (Icc lo up) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Φ := fun t p => (gf (clamp t) p 0).2
  let ST := fun t p => (gf (clamp t) p 0).1.1
  have eventuallyTime : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo s T := Ioo_mem_nhdsLT hts
  have pull : ∀ᶠ t in 𝓝[<] T, ∀ p ∈ I, V (ax.labelLine t z (Φ t p)) = ST t p := by
    filter_upwards [eventuallyTime] with t ht p hp
    let v : Icc s B := ⟨t,ht.1.le,ht.2.le.trans hTb⟩
    have hv : clamp t = v := clamp_eq v
    have act := actual v ht (ax.withLabel z p)
    simpa only [Φ,ST,hv,gf,(show (v:ℝ) = t from rfl),ax.labelLine_withLabel t z _ (inc hp)] using act.symm
  have mono : ∀ᶠ t in 𝓝[<] T, MonotoneOn (Φ t) I := by
    filter_upwards [eventuallyTime] with t ht
    let v : Icc s B := ⟨t,ht.1.le,ht.2.le.trans hTb⟩
    have hv : clamp t = v := clamp_eq v
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) ((gfx (clamp t) 0).snd)
    · intro p hp
      rw [isOpen_Ioo.interior_eq] at hp
      have hvT : (clamp t).val ∈ Ioc s T := by rw [hv]; exact ⟨ht.1,ht.2.le⟩
      have hD : HasDerivAt (Φ t) (G (clamp t,ax.withLabel z p) 1).2 p :=
        ((hd (clamp t) hvT).1 0 (by decide) p (incl hp)).snd
      exact hD.differentiableAt.differentiableWithinAt
    · intro p hp
      rw [isOpen_Ioo.interior_eq] at hp
      have hvT : (clamp t).val ∈ Ioc s T := by rw [hv]; exact ⟨ht.1,ht.2.le⟩
      have hD : HasDerivAt (Φ t) (G (clamp t,ax.withLabel z p) 1).2 p :=
        ((hd (clamp t) hvT).1 0 (by decide) p (incl hp)).snd
      rw [hD.deriv, (hd (clamp t) hvT).2 p (inc hp),hv]
      exact (hpos v ht (ax.withLabel z p)).le
  have termPos₁ (p : ℝ) (hp : p ∈ I) : P 1 p = (gf u p 0).1.2.1.1 :=
    (hd u ⟨hts,le_rfl⟩).2 p (inc hp)
  have baseId : ax.withLabel z a₀ = z := ax.withLabel_self z
  have zeroP : P 1 a₀ = 0 := by
    rw [termPos₁ _ ha]
    simpa only [gf,baseId] using zero
  have cEq : P 3 a₀ = c := by simp only [P,gf,baseId,fi 3 (by decide),c]; rfl
  have lφ : TendstoUniformlyOn Φ (P 0) (𝓝[<] T) I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    obtain ⟨δ,hδ,lim⟩ := uniform_left_trace_of_closed_chart hts hTb Fφ hφ ε he
    filter_upwards [Ioo_mem_nhdsLT (show T-δ < T by linarith)] with t ht p hp
    obtain ⟨hmem,result⟩ := lim t ht
    rw [dist_comm]
    simpa only [Φ,P,gf,Fφ,fi 0 (by decide),clamp_eq (⟨t,hmem⟩ : Icc s B)] using result (ax.withLabel z p)
  have lS : TendstoUniformlyOn ST (U 0) (𝓝[<] T) I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    obtain ⟨δ,hδ,lim⟩ := uniform_left_trace_of_closed_chart hts hTb FS hS ε he
    filter_upwards [Ioo_mem_nhdsLT (show T-δ < T by linarith)] with t ht p hp
    obtain ⟨hmem,result⟩ := lim t ht
    rw [dist_comm]
    simpa only [ST,U,gf,FS,fi 0 (by decide),clamp_eq (⟨t,hmem⟩ : Icc s B)] using result (ax.withLabel z p)
  obtain ⟨trace,htrace,profile⟩ := exact_cusp_left_trace (I := I) isOpen_Ioo (convex_Ioo _ _) ha
    (P := P) (U := U) (fun j _ => (gfx u (Fin.ofNat' 5 j)).snd) pderiv
    (fun j _ => (gfx u (Fin.ofNat' 5 j)).fst.fst) uderiv
    (fun p hp => (termPos₁ p hp).symm ▸ hn (ax.withLabel z p)) zeroP (cEq.symm ▸ curv)
    (Φ := Φ) (ST := ST) (V := fun t p => V (ax.labelLine t z p))
    lφ lS mono
    (Eventually.of_forall fun t => (gfx (clamp t) 0).snd) pull
  have stateId : U 0 a₀ = q.1 := by simp only [U,gf,baseId,fi 0 (by decide),q]; rfl
  have posId : P 0 a₀ = ϕ := by simp only [P,gf,baseId,fi 0 (by decide),ϕ]; rfl
  have vector : U 1 a₀ = b.R (Normal.Symbols.uk q) := by
    simpa only [U,gf,baseId,fi 1 (by decide),q] using polar
  exact ⟨curv,trace,by rwa [posId] at htrace,by rwa [stateId,cEq,vector] at profile⟩

end Cusp.StripNorm
#print axioms Cusp.StripNorm.closed_chart_left_profiles
