import TerminalActualClassification
import TerminalClosedFiberLimit

namespace Cusp.Cartesian
open Set Filter SimpleWave Strip Chain StripNorm Frame FromGraph
open Cusp.TerminalUpgrade
open scoped Topology ContDiff

variable {n k N : ℕ} {R ℒ : ℝ} {period : Fin n → ℝ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}
  {b : Normal.Symbols (Fin n) E} {K : Set (Q (Fin n) E)}
  {ref : Reference b f w x₀ K} {win : ShapeWindow ref}
  {S : Q (Fin n) E → LocalEnergy.Form E} {M H : ℝ}

set_option maxHeartbeats 3700000 in
theorem all_first_points_from_approximation (hr : 0 < ref.r) (hp : ∀ i, 0 < period i)
    (wave : Datum b A f w x₀) (prof : Branch.Profile A f w x₀ Ω)
    (test : UniformTest b S K M H) (compact : IsCompact K)
    {aux : Reg.Region e none (Axes.origin e none) (axes hr period hp).L E k N ℒ}
    {data V : Space n → E} {U W Y : ℕ → Space n → E} {Tᵢ : ℕ → ℝ}
    {τ ξ ρ T d Dext : ℝ} {outer : Set E}
    (hs : 0 < Plane.T w x₀-τ) (ht : ∀ i, Plane.T w x₀-τ < Tᵢ i)
    (lim : Tendsto Tᵢ atTop (𝓝 T))
    (hts : Plane.T w x₀-τ < T) (htb : T ≤ Plane.T w x₀+τ)
    (res : ∀ i, SmoothResult (axes hr period hp) win S A N (W i) τ (Tᵢ i) ξ ρ)
    (sol : ClassicalLimit (axes hr period hp) aux (cylinderVolume hr period hp) data
      (fun i => Reg.full (time n) (Plane.T w x₀-τ) (U i) (W i)) T V)
    (jets : ∀ x, time n x ∈ Ioo 0 T →
      LocalJets (fun i => Reg.full (time n) (Plane.T w x₀-τ) (U i) (W i)) x)
    (hd : 0 < d)
    (sep : ∀ v ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
      ref.track v (-(ref.r/4)) ≤ ref.track (Plane.T w x₀) 0-3*d ∧
        ref.track (Plane.T w x₀) 0+3*d ≤ ref.track v (ref.r/4))
    (close : ξ*(ref.c/100) ≤ d/2)
    (hy : ∀ i, ContDiff ℝ ∞ (Y i))
    (hper : ∀ i j, Function.Periodic (Y i) ((axes hr period hp).period j))
    (hbound : ∀ i v, v ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ) →
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) outer (Y i) v Dext)
    (hfar : ∀ i x, time n x ∈ Ico (Plane.T w x₀-τ) (Tᵢ i) →
      2*d < |longitudinal n x-ref.track (Plane.T w x₀) 0| → W i =ᶠ[𝓝 x] Y i) :
    let s := Plane.T w x₀-τ
    let B := Plane.T w x₀+τ
    let r := planeState (Fin n) (longitudinal n) (time n) (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let I := fun i => Ico s (min (Tᵢ i) B)
    let ax := axes hr period hp
    let Z := Icc (lower ref.r) (upper ref.r period)
    ∃ (g : ∀ i, I i → GraphInterval e none (some 0) (fun i : Fin n => some i.succ)
      b S ax.point r (longitudinal n) A (f x₀) ax.period s B)
      (F : ℕ → Fin 5 → ℝ → Z → Q (Fin n) E × ℝ)
      (sub : ℕ → ℕ) (G : Icc s B × Z → Fin 5 → Q (Fin n) E × ℝ),
      StrictMono sub ∧ Continuous G ∧
      TendstoUniformly (fun i z j => F (sub i) j (min z.1.val (Tᵢ (sub i))) z.2) G atTop ∧
      (∀ i p j z, F i j (p : I i) z = terminalPrefixJet (g := g i) j p z) ∧
      (∀ i (p : I i) z, (g i p).q (ax.point p z) ∈ K) ∧
      (∀ i (p : I i), (p:ℝ) ≤ (g i p).stop ∧
        (g i p).low (n+1) (planePosition (longitudinal n) (time n) ref.ξ (w ∘ ref.ξ)) p
          ≤ ξ*(ref.c/100)) ∧
      (∀ (u : Icc s B), u.val ∈ Ioo s T → ∀ z,
        (G (u,z) 0).1.1 = V (ax.labelLine u z (G (u,z) 0).2)) ∧
      (∀ (u : Icc s B), u.val ∈ Ioo s T → ∀ z,
        0 < (G (u,z) 0).1.2.1.1) ∧
      (∀ z, 0 ≤ (G (⟨T,hts.le,htb⟩,z) 0).1.2.1.1) ∧
      (∃ z, (G (⟨T,hts.le,htb⟩,z) 0).1.2.1.1 = 0) ∧
      ∀ x, PhysicalGradientSingular (time n) (spatialGradSize V) T x ↔
        ∃ (z : Z) (m : Fin n → ℤ), let g := G (⟨T,hts.le,htb⟩,z) 0
          g.1.2.1.1 = 0 ∧ ax.labelLine T z g.2 + latticeShift period m = x := by
  intro s B r I ax Z
  obtain ⟨g,F,sub,G,C,hsub,hG,hC,hlim,hF,hTi,hK,hStop,hn,hzero,hchart⟩ :=
    finite_solution_graph wave res test compact hs ht lim hts htb sol jets
  have bound := exterior_spatialGradSize hr hp prof sol hs.le htb lim hy hper hbound hfar
  have pos (u : Icc s B) (hu : u.val ∈ Ioo s T) (z : Z) :
      0 < (G (u,z) 0).1.2.1.1 :=
    (mul_pos ref.positive (sub_pos.mpr hu.2)).trans_le (hchart u hu z).2.2.1
  refine ⟨g,F,sub,G,hsub,hG,hlim,hF,hK,hStop,fun u hu z => (hchart u hu z).2.1,pos,hn,hzero,?_⟩
  apply classify_actual_finite_graph (b := b) (p := ref.track (Plane.T w x₀) 0)
    hr hp hts htb hd hC sol.per G hG hn ?_ ?_ bound
  · intro u hu z
    have fact := hchart u hu z
    exact ⟨pos u hu z,fact.2.2.2.1,fact.2.2.2.2.1,fact.2.2.2.2.2.1⟩
  · intro u hu
    have h := sep u u.prop
    exact ⟨ref.track u,(by simpa only [neg_div] using h.1),h.2,fun z => (hchart u hu z).2.2.2.2.2.2.trans close⟩

end Cusp.Cartesian

#print axioms Cusp.Cartesian.all_first_points_from_approximation
