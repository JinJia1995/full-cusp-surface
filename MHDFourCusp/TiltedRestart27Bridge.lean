import MHDFourCusp.TiltedRestart27Uniform
import MHDFourCusp.TiltedRestart27Patch
import MHDFourCusp.LowerMatrixTrace

/-!
# Atlas continuation from the actual two side cylinders

The old paid cut is aligned with the periodic atlas on the given
development. The endpoint displacement is obtained from the single
time letter on that same chart. The result holds uniformly in *all*
old joining times, including times arbitrarily close to the supremum.
-/
set_option autoImplicit false
set_option maxRecDepth 9800
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullBoundary
open Cartesian (time spaceProj)
open FullCover (Angles Slope)
open PressureRows (Chart db label)
open PressureEnergy (Box)
open Divergence (dt)
open PressureWord (jet Smooth state)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_event clockMap_smooth)
open PressureWord.Top (Cell cutMinimum lowerLapse)
open PressureWord.Top.Joint (Cut PaidSlice)
open PressureWord.Recovery.Product (pulledPositionJet)
open PressureWord.Top.Joint.Collar (Interior foot)
open PressureWord.Top.Joint.Fiber (torusProfile torusProfile_smooth torusProfile_normal)
open Terminal.EntranceCell (Radius branch physical on_domain MatchesFace)
open Terminal.EntranceCell.Compression.Tilted
  (Lapse atlas sectionPoint position Represents)
open scoped ContDiff

theorem clock_section {B : Box} {k : Cut} (hg : Lapse B k.g)
    (timeEq : k.t = Cartesian.time 2) (baseEq : k.d₀ = B.start • dt) (s : ℝ) (x : Space) :
    k.F (event s x) = sectionPoint B k.g s x := by
  have hF : k.F = clockMap B.start k.g := by rw [Cut.F,timeEq,baseEq]; rfl
  have fixed : k.g (event s x) = k.g (event 0 x) := hg.fixed s x
  rw [hF,clockMap_event,fixed]
  rfl

theorem restart_threshold :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ (j : Family) (κ H : ℝ), Radius j κ H → ∀ A D Y C : ℝ,
    0 ≤ A → 0 ≤ D → 0 ≤ Y →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (q : Chart) (φ : Divergence.Scalar) (k : Cut) (B b : Box)
      (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B k.g)
      (c l r η m T : ℝ) (z₀ : Angles) (d : ℝ) (p₀ : FullCover.Slope),
      0 < B.start → 0 < T → T ≤ 2*ε^50 → η ≤ ρ → 0 < m → 16 ≤ k.N →
      b.lo 0 < b.hi 0 → (∀ i : Fin 2, b.lo i.succ = 0) →
      (∀ i : Fin 2, b.hi i.succ = 2*Real.pi) →
      (∀ i : Fin 2, B.lo i.succ = 0) → (∀ i : Fin 2, B.hi i.succ = 2*Real.pi) →
      q.u = MHDFourCusp.Terminal.EntranceCell.physical u → q.e = branch j ε → k.q = position q φ →
      k.t = Cartesian.time 2 → k.d₀ = B.start • dt →
      k.g = lowerLapse (torusProfile z₀ d p₀) ε → ε*d ≤ 1/12 → ‖p₀‖ ≤ d →
      (∀ z ∈ Icc B.lo B.hi, dist (q.args (event B.start z)) (rest,0) ≤ C*ε) →
      MatchesFace B q B k.q →
      (∀ s ∈ Ico 0 T, (atlas q u.dom u.sol c sub hg).Runs φ s) →
      (∀ s ∈ Ico 0 T, m ≤ cutMinimum b (k.q.J ∘ k.F) s) →
      (∀ s ∈ Ico 0 T, ∀ z : Cell b, ∀ᶠ x in 𝓝 (event s z), Smooth k.q (k.F x)) →
      (∀ s ∈ Ico 0 T, ∀ z : Cell b, z.val 0 = b.lo 0 ∨ z.val 0 = b.hi 0 →
        ‖jet [none] (k.q.Φ ∘ k.F) (event s z)‖ ≤ Y) →
      (∃ E : ℝ, ∀ s ∈ Ico 0 T,
        PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state k.q ∘ k.F)
          (pulledPositionJet k.q k.F) k.N ε E s) →
      (∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
        ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) →
      (∀ z : Cell b, ∀ w, (z.val 0 = b.lo 0 ∧ w = l) ∨ (z.val 0 = b.hi 0 ∧ w = r) →
        |q.Φ (event B.start z)-w| ≤ D*ε^26 ∧
        Interior u q.u B.start (ε^8/4) (6*ε^50) ε A (2*k.N+1) (foot q B.start z) ∧
        ∀ p, B.start ≤ time 2 p → time 2 p-B.start ≤ 6*ε^50 →
          ‖spaceProj 2 p-foot q B.start z‖ ≤ ε^8/4 → q.u p ∈ Metric.ball rest η) →
      ∃ τ > (0:ℝ), ∀ s ∈ Ico 0 T, (atlas q u.dom u.sol c sub hg).Patch φ s (s+τ) := by
  obtain ⟨ρ,hρ,safe,physicalRestart⟩ := uniform_physical_restart
  refine ⟨ρ,hρ,safe,?_⟩
  intro j κ H spec A D Y C hA hD hY
  let D' := max D (2*Y)
  have hD' : 0 ≤ D' := hD.trans (le_max_left _ _)
  filter_upwards [physicalRestart j κ H spec A D' C hA hD',self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε restart he he₁
  change 0 < ε at he
  change ε < 1 at he₁
  intro ξ u hu q φ k B b sub hg c l r η m T z₀ d p₀ ht₀ hT cap hη hm hN width hlo hhi
    hpLo hpHi hphys heq hq timeEq baseEq rate small hp start sameFace runs floor near cost
    mass drift ends
  have agree (p) (h : p ∈ u.dom) : q.u p = u.sol p := by rw [hphys,on_domain u h]
  have eq : k.q.e = branch j ε := by rw [hq]; exact heq
  have smooth : ContDiff ℝ ∞ k.g := by
    rw [rate]
    exact contDiff_const.add (contDiff_const.mul (torusProfile_smooth z₀ d p₀))
  have normal (p) (h : ℝ) : k.g (p+h • db) = k.g p := by
    rw [rate,lowerLapse,lowerLapse,torusProfile_normal]
  have bound : let f := fun x => k.g (event 0 x)
      ContDiff ℝ ∞ f ∧ HeightPeriods f ∧
      ∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2 := by
    rw [rate]
    exact rate_bounds z₀ he small hp
  have hF : k.F = clockMap B.start k.g := by rw [Cut.F,timeEq,baseEq]; rfl
  have smoothF : ContDiff ℝ ∞ k.F := by rw [hF]; exact clockMap_smooth _ smooth
  have live (s : ℝ) (hs : s ∈ Ico 0 T) (z : Cell b) :
      let p := k.F (event s z)
      k.q.graph p ∈ u.dom ∧ k.q.u =ᶠ[𝓝 (k.q.graph p)] u.sol ∧
      k.q.e.ℓ (k.q.U p) = z.val 0+c ∧ k.q.J p ≤ 1 ∧
      ‖state k.q p - state q (event B.start z)‖ ≤ ε^5 := by
    intro p
    have rep : Represents u.dom u.sol k.q c p := by
      unfold p
      rw [hq,clock_section hg timeEq baseEq]
      exact (runs s hs).valid s (right_mem_Icc.mpr hs.1) z
    have lab : label p = z.val 0 := by
      unfold p
      rw [clock_section hg timeEq baseEq]
      exact PressureWord.LowerMatrix.label _ _
    refine ⟨rep.inside,rep.field,rep.gauge.self_of_nhds.trans (by rw [lab]),(drift s hs z).1,?_⟩
    have same : state k.q (event B.start z) = state q (event B.start z) :=
      (sameFace.state_germ z (sub z.property)).eq_of_nhds
    rw [← same]
    exact (drift s hs z).2
  have get := restart u hu q k b B.start c l r η m T ht₀ hT cap hη hm hN width hlo hhi
    agree eq timeEq baseEq smooth hg.fixed normal bound.1 bound.2.1 bound.2.2
    (fun z => start z (sub z.property)) floor near mass live
  have support (s : ℝ) (hs : s ∈ Ico 0 T) (z : Cell b)
      (hz : z.val 0 = b.lo 0 ∨ z.val 0 = b.hi 0) :
      |k.q.Φ (k.F (event s z))-q.Φ (event B.start z)| ≤ D'*ε^41 := by
    have start : k.q.Φ (k.F (event 0 z)) = q.Φ (event B.start z) := by
      rw [hq,clock_section hg timeEq baseEq]
      exact (runs s hs).initial z
    have old (v : ℝ) (hv : v ∈ Icc 0 s) : v ∈ Ico 0 T := ⟨hv.1,hv.2.trans_lt hs.2⟩
    have step := endpoint_displacement (y := z.val) (q₀ := q) (t₀ := B.start)
      (show s ∈ Icc 0 (2*ε^50) from ⟨hs.1,hs.2.le.trans cap⟩) hY smoothF
      (fun v hv => (near v (old v hv) z).self_of_nhds)
      (fun v hv => cost v (old v hv) z hz) start
    exact step.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_of_le_one he.le he₁.le (by decide : 41 ≤ 50)) (pow_pos he 50).le hD')
  obtain ⟨τ,hτ,fibres⟩ := get (by
    intro y hy v w hw
    have hv : v ∈ Icc (b.lo 0) (b.hi 0) := by
      rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact left_mem_Icc.mpr (b.sides 0)
      · exact right_mem_Icc.mpr (b.sides 0)
    let z : Cell b := ⟨normalPoint v y,
      ⟨fun j => Fin.cases hv.1 (fun i => (hlo i).symm ▸ (hy i).1) j,
       fun j => Fin.cases hv.2 (fun i => (hhi i).symm ▸ (hy i).2) j⟩⟩
    obtain ⟨base,rest⟩ := ends z w hw
    rw [← event_normalPoint]
    exact ⟨base.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos he 26).le),
      fun s hs => support s hs z (hw.imp And.left And.left),rest⟩)
  refine ⟨τ,hτ,?_⟩
  intro s hs
  refine patch_of_fixed_fibres (κ := κ) (W := sideWidth ε) (l := l) (r := r)
    u he ht₀ hs.1 hτ normal hpLo hpHi hphys (runs s hs) ?_
  intro y hy
  have h := fibres s hs y hy
  rw [hq] at h
  exact h

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.restart_threshold
