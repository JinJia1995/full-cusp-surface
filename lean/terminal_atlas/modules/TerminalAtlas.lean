import TerminalAllFirstPoints
import TerminalClosedChartProfiles

namespace Cusp.Cartesian

open Set Filter SimpleWave Strip Chain StripNorm Frame FromGraph MeasureTheory
open Cusp.TerminalUpgrade
open scoped Topology ContDiff
open Asymptotics

/-- A terminal atlas on one transverse cell, extended by the actual periods.
The coefficient uses the second derivative of the terminal spacing in the
longitudinal label and the corresponding state derivative. The trace is
defined by approaching the first time from below in physical coordinates. -/
def TerminalCuspAtlas {n : ℕ} {R : ℝ} (hr : 0 < R)
    (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Space n → E) (T : ℝ) : Prop :=
    let ax := axes hr period hp
    let Z := Icc (lower R) (upper R period)
    ∃ (P J J₁ J₂ : Z → ℝ) (q r : Z → E),
      Continuous P ∧ Continuous J ∧ (∀ z, 0 ≤ J z) ∧ (∃ z, J z = 0) ∧
      (∀ x, PhysicalGradientSingular (time n) (spatialGradSize V) T x ↔
        ∃ (z : Z) (m : Fin n → ℤ), J z = 0 ∧ ax.labelLine T z (P z) + latticeShift period m = x) ∧
      ∀ z : Z, J z = 0 →
        z.val ax.k ∈ Ioo (-R) R ∧
        HasDerivAt (fun a => q (ax.withLabel z a)) (r z) (z.val ax.k) ∧
        (∀ a ∈ Ioo (-R) R,
          HasDerivAt (fun u => P (ax.withLabel z u)) (J (ax.withLabel z a)) a ∧
          HasDerivAt (fun u => J (ax.withLabel z u)) (J₁ (ax.withLabel z a)) a ∧
          HasDerivAt (fun u => J₁ (ax.withLabel z u)) (J₂ (ax.withLabel z a)) a) ∧
        0 < J₂ z ∧ r z ≠ 0 ∧ ∃ trace : ℝ → E,
        (∀ m : Fin n → ℤ, ∀ᶠ h in 𝓝 (0:ℝ),
          Tendsto (fun t => V (ax.labelLine t z (P z+h) + latticeShift period m))
            (𝓝[<] T) (𝓝 (trace h))) ∧
        (fun h => trace h - q z - signedCbrt h • (signedCbrt (6 / J₂ z) • r z))
          =O[𝓝 0] (fun h => |h| ^ (2/3 : ℝ))

variable {n k N : ℕ} {ℒ : ℝ} {period : Fin n → ℝ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}
  {b : Normal.Symbols (Fin n) E} {K : Set (Q (Fin n) E)}
  {ref : Reference b f w x₀ K} {win : ShapeWindow ref}
  {S : Q (Fin n) E → LocalEnergy.Form E} {M H : ℝ}

set_option maxHeartbeats 4100000 in
theorem terminal_cusp_atlas_from_approximation (hr : 0 < ref.r) (hp : ∀ i, 0 < period i)
    (wave : Datum b A f w x₀) (prof : Branch.Profile A f w x₀ Ω)
    (test : UniformTest b S K M H) (compact : IsCompact K)
    {aux : Reg.Region e none (Axes.origin e none) (axes hr period hp).L E k N ℒ}
    {data V : Space n → E} {U W Y : ℕ → Space n → E} {Tᵢ : ℕ → ℝ}
    {τ ξ ρ T d Dext : ℝ} {outer : Set E}
    (hs : 0 < Plane.T w x₀-τ) (ht : ∀ i, Plane.T w x₀-τ < Tᵢ i)
    (lim : Tendsto Tᵢ atTop (𝓝 T))
    (hts : Plane.T w x₀-τ < T) (htb : T ≤ Plane.T w x₀+τ)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ win.tol) (nearTime : |T - Plane.T w x₀| ≤ ξ/100)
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
    TerminalCuspAtlas hr period hp V T := by
  obtain ⟨g,F,sub,G,hsub,hG,hlim,hF,hK,hStop,actual,pos,hn,zero,sing⟩ :=
    all_first_points_from_approximation hr hp wave prof test compact hs ht lim hts htb
      res sol jets hd sep close hy hper hbound hfar
  let ax := axes hr period hp
  let Z := Icc (lower ref.r) (upper ref.r period)
  let u := (⟨T,hts.le,htb⟩ : Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ))
  let P : Z → ℝ := fun z => (G (u,z) 0).2
  let J (j : Fin 5) : Z → ℝ := fun z => (G (u,z) j).1.2.1.1
  let q : Z → E := fun z => (G (u,z) 0).1.1
  let v : Z → E := fun z => (G (u,z) 1).1.1
  have cG (j : Fin 5) : Continuous (fun z : Z => G (u,z) j) :=
    (continuous_apply j).comp (hG.comp (continuous_const.prodMk continuous_id))
  refine ⟨P,J 0,J 1,J 2,q,v,(cG 0).snd,(cG 0).fst.snd.fst.fst,hn,zero,sing,?_⟩
  intro z hz
  have hStop' i p := (hStop i p).1
  obtain ⟨inside,_,polar,nz⟩ := closed_terminal_zero_geometry wave test compact hsub ht hts htb lim hG
    hlim hF hStop hK hn hξ0 hξ nearTime z hz
  obtain ⟨deriv,spacing⟩ := closed_graph_fiber_derivatives hsub ht htb lim hG
    hlim hF hStop' u ⟨hts,le_rfl⟩ z
  have hz_in : z.val ax.k ∈ Ioo (-ref.r) ref.r := abs_lt.mp (inside.trans win.small)
  have eq := third_position_eq_spacing_second isOpen_Ioo deriv
    (fun p hp => spacing p (Ioo_subset_Icc_self hp)) (z.val ax.k) hz_in
  rw [ax.withLabel_self] at eq
  obtain ⟨curv,trace,htr,hshape⟩ := closed_chart_left_profiles wave test compact hsub ht hts htb lim hG
    hlim hF hStop hK actual pos hn hξ0 hξ nearTime z hz
  have eq' : (G (u,z) 3).2 = J 2 z := eq
  have stateDeriv : HasDerivAt (fun a => q (ax.withLabel z a))
      (v (ax.withLabel z (z.val ax.k))) (z.val ax.k) := (deriv 0 (by decide) (z.val ax.k) hz_in).fst.fst
  rw [ax.withLabel_self] at stateDeriv
  refine ⟨hz_in,stateDeriv,fun a ha => ⟨?_,(deriv 0 (by decide) a ha).fst.snd.fst.fst,
      (deriv 1 (by decide) a ha).fst.snd.fst.fst⟩,
    (show 0 < J 2 z from eq' ▸ curv),?_,trace,?_,?_⟩
  · have d : HasDerivAt (fun p => P (ax.withLabel z p)) (G (u,ax.withLabel z a) 1).2 a := (deriv 0 (by decide) a ha).snd
    rw [spacing a (Ioo_subset_Icc_self ha)] at d
    exact d
  · intro hv
    change b.ℓ (v z) = 1 at nz
    rw [hv,map_zero] at nz
    exact zero_ne_one nz
  · intro m
    exact htr.mono fun h hh => left_trace_lattice_translate hr hp sol.per z m hh
  · have ep : (G (u,z) 3).2 = J 2 z := eq
    have ev : b.R (Normal.Symbols.uk (G (u,z) 0).1) = v z := polar.symm
    rwa [ep,ev] at hshape

end Cusp.Cartesian
#print axioms Cusp.Cartesian.terminal_cusp_atlas_from_approximation
