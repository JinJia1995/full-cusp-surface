import TerminalGraphActualLimit
import TerminalActualSubsequence

namespace Cusp.StripNorm
open Set Filter Frame Chain Weights SimpleWave Strip FromGraph MeasureTheory
open scoped Topology ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {n : ℕ} {lo up : Point n}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
  {win : ShapeWindow ref} {N k : ℕ} {ℒ : ℝ} {τ ξ ρ T : ℝ} {Tᵢ : ℕ → ℝ}
  {aux : Reg.Region e t (Axes.origin e t) ax.L E k N ℒ}
  {m : Measure (ℝ × Icc lo up)} {data V : D → E}
  {U W : ℕ → D → E} {M H : ℝ}

set_option maxHeartbeats 4200000 in
theorem finite_solution_graph (wave : Datum b A f w x₀)
    (res : ∀ i, SmoothResult ax win S A N (W i) τ (Tᵢ i) ξ ρ)
    (test : UniformTest b S K M H) (compact : IsCompact K)
    (hs : 0 < Plane.T w x₀-τ) (ht : ∀ i, Plane.T w x₀-τ < Tᵢ i)
    (lim : Tendsto Tᵢ atTop (𝓝 T))
    (hts : Plane.T w x₀-τ < T) (htb : T ≤ Plane.T w x₀+τ)
    (sol : ClassicalLimit ax aux m data (fun i => Reg.full θ (Plane.T w x₀-τ) (U i) (W i)) T V)
    (jets : ∀ x, θ x ∈ Ioo 0 T → LocalJets (fun i => Reg.full θ (Plane.T w x₀-τ) (U i) (W i)) x) :
    let s := Plane.T w x₀-τ
    let B := Plane.T w x₀+τ
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let I := fun i => Ico s (min (Tᵢ i) B)
    ∃ (g : ∀ i, I i → GraphInterval e t a y b S ax.point r l A (f x₀) ax.period s B)
      (F : ℕ → Fin 5 → ℝ → Icc lo up → Q ι E × ℝ)
      (sub : ℕ → ℕ) (G : Icc s B × Icc lo up → Fin 5 → Q ι E × ℝ)
      (C : ℝ),
      StrictMono sub ∧ Continuous G ∧ 0 < C ∧
      TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop ∧
      (∀ i p j z, F i j (p : I i) z = terminalPrefixJet (g := g i) j p z) ∧
      (∀ i, Tᵢ i < B) ∧
      (∀ i (p : I i) z, (g i p).q (ax.point p z) ∈ K) ∧
      (∀ i (p : I i), (p:ℝ) ≤ (g i p).stop ∧
        (g i p).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) p ≤ ξ*(ref.c/100)) ∧
      (∀ z, 0 ≤ (G (⟨T,hts.le,htb⟩,z) 0).1.2.1.1) ∧
      (∃ z, (G (⟨T,hts.le,htb⟩,z) 0).1.2.1.1 = 0) ∧
      (∀ (u : Icc s B), u.val ∈ Ioo s T → ∀ z, let J := (G (u,z) 0).1.2.1.1
        let X := ax.labelLine u z (G (u,z) 0).2
        (G (u,z) 0).1 ∈ K ∧ (G (u,z) 0).1.1 = V X ∧
        ref.c*(T-u.val) ≤ J ∧ J * b.ℓ (directional e a V X) = 1 ∧
        J * ‖directional e a V X‖ ≤ C ∧
        (∀ j, J * ‖directional e (y j) V X‖ ≤ C) ∧
        |(G (u,z) 0).2 - ref.track u (z.val ax.k)| ≤ ξ*(ref.c/100)) := by
  intro s B r I
  obtain ⟨g,F,sub,G,hsub,hG,hlim,hF,hTi,hStop,hK,actual,hn,hz⟩ :=
    smooth_approximation_closed_graph wave res hs ht lim hts htb
  obtain ⟨C,hC,transfer⟩ := Cusp.TerminalUpgrade.graph_regular_limit (s := s)
    (U := U ∘ sub) (W := W ∘ sub) test compact (sol.subseq_actual jets hsub)
    (fun x hx => (jets x hx).subseq_actual hsub)
  refine ⟨g,F,sub,G,C,hsub,hG,hC,hlim,hF,hTi,hK,hStop,hn,hz,?_⟩
  intro u hu z J X
  let q := fun i => (F (sub i) 0 u z).1
  let p := fun i => (F (sub i) 0 u z).2
  have clock := lim.comp hsub.tendsto_atTop
  have live : ∀ᶠ i in atTop, u.val < Tᵢ (sub i) := clock.eventually (lt_mem_nhds hu.2)
  have l0 := ((continuous_apply 0).tendsto (G (u,z))).comp (hlim.tendsto_at (u,z))
  have l' : Tendsto (fun i => F (sub i) 0 u z) atTop (𝓝 (G (u,z) 0)) := by
    apply l0.congr'
    filter_upwards [live] with i hi
    exact congrArg (fun v => F (sub i) 0 v z) (min_eq_left hi.le)
  have atP : ∀ᶠ i in atTop, let x := ax.labelLine u z (p i)
      q i ∈ K ∧ q i = recover a y b (physicalJet e (W (sub i)) x) ∧
      ref.c*(Tᵢ (sub i)-u.val) ≤ (q i).2.1.1 ∧ 0 < (q i).2.1.1 ∧
      (q i).2.1.1 = (b.ℓ (directional e a (W (sub i)) x))⁻¹ ∧
      |p i - ref.track u (z.val ax.k)| ≤ ξ*(ref.c/100) := by
    filter_upwards [live] with i hi
    let v : I (sub i) := ⟨u,u.prop.1,lt_min hi (hu.2.trans_le htb)⟩
    have hv : F (sub i) 0 u z = join (g (sub i) v).q (g (sub i) v).φ (ax.point u z) := by
      rw [show F (sub i) 0 u z = terminalPrefixJet (g := g (sub i)) 0 u z from hF (sub i) v 0 z]
      have hp : (u:ℝ) ∈ Ico (Plane.T w x₀-τ) (min (Tᵢ (sub i)) (Plane.T w x₀+τ)) := v.prop
      simp only [terminalPrefixJet,dif_pos hp,Fin.val_zero,List.replicate_zero]
      rfl
    simp only [p,q,hv,join]
    exact ⟨hK (sub i) v z,actual (sub i) v z⟩
  have hQ := (continuous_fst.tendsto _).comp l'
  have hP := (continuous_snd.tendsto _).comp l'
  have hj : Tendsto (fun j => (q j).2.1.1) atTop (𝓝 J) :=
    (continuous_snd.fst.fst.tendsto _).comp hQ
  obtain ⟨km,state,_,inv,long,tr⟩ :=
    transfer hu hs.le z (φ := p) hP (q := q) hQ (m := 0)
      (atP.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2.1.le,h.2.2.2.1,h.2.2.2.2.1⟩)
  have prod := (tendsto_const_nhds.mul (clock.sub_const (u:ℝ)) :
    Tendsto (fun i => ref.c*(Tᵢ (sub i)-u.val)) atTop (𝓝 (ref.c*(T-u.val))))
  have low : ref.c*(T-u.val) ≤ J :=
    le_of_tendsto_of_tendsto prod hj (atP.mono fun _ h => h.2.2.1)
  have dev := le_of_tendsto (hP.sub_const (ref.track u (z.val ax.k))).abs
    (atP.mono fun _ h => h.2.2.2.2.2)
  exact ⟨km,state,low,inv,long,tr,dev⟩

end Cusp.StripNorm

#print axioms Cusp.StripNorm.finite_solution_graph
