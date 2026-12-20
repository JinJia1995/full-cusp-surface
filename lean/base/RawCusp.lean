import PreReference
import RegularCusp
import DataSupply
import FootAgreement

/-!
# The cusp criterion in terms of the prescribed initial data

Choose the center and radius of the modification from the reference
wave. The speed of propagation then fixes the time window. The smallness
threshold for the prescribed trace is uniform in the perturbed field.

The first conclusion supplies regular solutions on two finite cells
under a local continuation hypothesis on the first cell. The second
conclusion applies to any such pair that participates in the physical
evolution. It uses the Cauchy trace and the bases of the comparison
domains to prove agreement at the entrance and on the sides.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable [CompleteSpace D]

set_option maxHeartbeats 16000000 in
theorem cauchy_cusp
    (wave : Datum b A f w x₀)
    {α : ℝ} (ha : 0 < α) (upper : ∀ u, α * deriv w u ≤ 1)
    (laws : SymbolLaws b S A K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (pos : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < S z v v)
    (symm : ∀ z ∈ K, ∀ v w, S z v w = S z w v)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref) (d L₀ : ℝ),
    0 < d ∧ 0 < L₀ ∧
    let center := ref.track (Plane.T w x₀) 0
    let cut := Reg.restartCut l center d
    ContDiff ℝ ∞ cut ∧ (∀ x, cut x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, |l x-center| ≤ d/2 → cut x = 0) ∧ (∀ x, d ≤ |l x-center| → cut x = 1) ∧
    ∀ ν : ℝ, 0 ≤ ν → ∃ σ : ℝ, 0 < σ ∧ σ ≤ ref.r ∧
    ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r)
      (τ : ℝ), 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let C := ref.corridor
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    let g₀ := f ∘ l
    let v₁ := f ∘ preLabel w x₀ α t₀ θ l
    (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {k : ℕ} (L : ℝ), L₀ ≤ L →
    ∀ (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k),
    pre.start = 0 → pre.stop = t₀ → aux.start = t₀ →
    first.d.left t₀ ≤ aux.lo → aux.up ≤ first.d.right t₀ →
    (∀ i, i ≠ ax.k → pre.up i-pre.lo i = aux.up i-aux.lo i) →
    pre.Reference v₁ →
    ∀ v₂ : D → E,
    aux.Cauchy (Reg.modify cut U₀ v₁) v₂ → aux.Reference v₂ →
    Reg.Cone.Transverse aux.lo aux.up (Axes.origin e t) ax.L ax.k aux.start aux.stop v₂ v₂ →
    Reg.AuxiliarySlab ref ax A first second v₂ τ →
    aux.NearSolve ax.k (Reg.modify cut U₀ v₁) →
    ∀ η : ℝ, 0 < η →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 → ξ ≤ win.tol →
    ∀ f₀ : D → E, ContDiff ℝ ∞ f₀ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L f₀ g₀ 0 ≤ (ξ*δ)^2 →
    (pre.EarlyFlow ax.k v₁ η f₀ → ∃ u₁ u₂, pre.Cauchy f₀ u₁ ∧
      Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂) ∧
    ∀ (u₁ u₂ : D → E), pre.Cauchy f₀ u₁ → Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    ∀ T : ℝ, t₀ < T →
    ∀ field : D → E,
    let F := prefixField θ (e t) t₀ (min T Tmax) field
    (∀ x, θ x ∈ Ioo 0 (min T Tmax) → ContDiffAt ℝ ∞ field x) →
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
      (run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax F (n+1) K μ n u₁ u₂),
    (∀ v, Reg.Footprints ref ax aux (Set.range (run.slices t₀)) u₁ u₂ (F v) τ v d ν) →
    (∀ v z, θ (run.Y v z) = (v : ℝ)) →
    (∀ s ∈ Ioo t₀ (min T Tmax), ∀ z p, ∃ u, run.slices s u = ax.labelLine s z p) →
    (∀ v, ∀ z ∈ run.center v, ∃ z' p, p ∈ Icc (C.left v) (C.right v) ∧
      X v z' + (p-l (X v z')) • e a = run.Y v z) →
    (∀ v : Ico t₀ (min T Tmax), RootRange ax b U₀ C field t₀ v K) ∧
    (∀ v : Ico t₀ (min T Tmax), Increasing ax b C field t₀ v) ∧
    (∀ s ∈ Ico t₀ (min T Tmax), ∀ z p, p ∈ Icc (C.left s) (C.right s) →
      (1+c)⁻¹ ≤ branchSlope e a l b field (X s z) p) ∧
    ∃ (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ ax.period t₀ v)
      (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax)
      (J : ℝ → Icc lo up → ℝ),
    (∀ v, OnCorridor C (F v) (h v)) ∧ SameFibers h ∧ (∀ v, Realizes (h v) (g v)) ∧
    FieldLabels ax field C g J ∧
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s ∧
      (g v).energy (Cell.cellVolume lo up) (n+1) N ψ s ≤ ξ/2 ∧
      (g v).low (n+1) ψ s ≤ ξ*(c/100)) ∧
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G P₁ : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      Continuous P₁ ∧ TendstoUniformly (fun v z => (g v).φ (X v z)) P₁ atTop ∧
      (∀ v z, |((g v).φ (X v z) - ψ (X v z)) - (P₁ z - ψ (X T z))| ≤ ξ*(c/100)*(T-v)) ∧
      (∀ z, |P₁ z - ψ (X T z)| ≤ ξ*(c/100)) ∧ Longitudinal ax win ξ G P₁ ∧
      AlongLabels ax (fun _ => field) h g J G P₁ c ∧ EulerianRate ax win field g T G ∧
      PointwiseCusp ax win field g T G ∧
      ∃ z, G z = 0 ∧ Breakdown h g z c ∧
        Tendsto (fun v => ‖directional e a field (graphMap e a l (g v).φ (X v z))‖)
          atTop atTop ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨M,H,test⟩ := uniform_test p (fun z hz => (hs z hz).continuousAt.continuousWithinAt)
    pos symm
  obtain ⟨ref,win,σ₁,L₀,h₁,h₁r,hL₀,step⟩ := test.regular_cusp
    (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l) wave laws hs hnorm hd p hv hadj room
  obtain ⟨d,hD,separation⟩ := ref.side_gap wave
  refine ⟨ref,win,d,L₀,hD,hL₀,?_⟩
  intro center cut
  have smoothCut := Reg.restartCut_smooth l center hD
  refine ⟨smoothCut,Reg.restartCut_range l center hD,fun _ => Reg.restartCut_zero hD,
    fun _ => Reg.restartCut_one hD,?_⟩
  intro ν hν
  obtain ⟨σ₂,h₂,clear⟩ := separation ν hν
  refine ⟨min σ₁ σ₂,lt_min h₁ h₂,(min_le_left _ _).trans h₁r,?_⟩
  intro lo up ax τ hτ short tstar t₀ Tmax C r ψ X c U₀ g₀ v₁ span
  obtain ⟨N₀,estimate⟩ := step ax τ hτ (short.trans (min_le_left _ _)) span
  have gap := clear τ hτ (short.trans (min_le_right _ _))
  refine ⟨N₀,?_⟩
  intro N hN k L hL pre aux first second start stop restart left right same
    room₁ v₂ ref₂ room₂ per₂ data localSolve η hη
  have before : τ < tstar :=
    ((short.trans (min_le_left _ _)).trans h₁r).trans_lt ref.time
  have time : t₀ ∈ Ico 0 (Plane.T w x₀) :=
    ⟨(sub_pos.mpr before).le,sub_lt_self _ hτ⟩
  have hg : ContDiff ℝ ∞ g₀ := wave.smooth.comp l.contDiff
  obtain ⟨ref₁,per₁⟩ := Reg.pre_reference (ref := ref) wave ax ha upper time start stop data.preLaw
  have slabs := data.complete (Reg.plane_track wave ref θ l ha upper time _ _)
  have spatial : ∀ i, i ≠ t → ∃ w, ax.L w = e i := by
    intro i hi
    rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
    · exact ⟨_,ax.normal⟩
    · exact ⟨_,ax.transverse j⟩
  have join : Reg.Handoff pre aux first t₀ cut :=
    ⟨start,stop,restart,left,right,spatial,smoothCut⟩
  obtain ⟨ρ,d₁,hρ,hρc,hd₁,bound⟩ := estimate N hN L hL pre aux first second cut join
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨d₂,hd₂,solve⟩ := Reg.supply join U₀ g₀ v₁ v₂ hg ref₁ room₁ per₁ ref₂ room₂ per₂
    localSolve same (Reg.restartCut_period ax _ _ _ _ center d) hη
  have hδ := lt_min hd₁ hd₂
  refine ⟨ρ,min d₁ d₂,hρ,hρc,hδ,?_⟩
  intro ξ hx hx' tiny f₀ hf mass
  constructor
  · intro flow
    exact solve f₀ hf flow (mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
      ((mul_le_of_le_one_left hδ.le hx').trans (min_le_right _ _)) 2))
  intro u₁ u₂ u₀ sol T hT field F smooth Z inst μ run feet
  have original := u₀.mass_eq ref₁ spatial hf hg
  rw [start] at original
  have initial := original.le.trans (mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) 2))
  have agree (v : Ico t₀ (min T Tmax)) : Reg.ArcAgreement ref ax u₁ u₂ (F v) τ v := by
    have trace : EqOn (F v) u₁ (Set.range (run.slices t₀)) := by
      rintro _ ⟨z,rfl⟩
      exact (run.solution v).1 z
    exact (feet v).agreement trace hD sol gap (lt_min_iff.mp v.property.2).2.le
  exact bound T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol initial field smooth slabs agree run

end
end Cusp.StripNorm
