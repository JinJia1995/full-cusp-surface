import MHDFourCusp.TiltedRestart27WeakFour
import MHDFourCusp.FirstLimitSlice
import MHDFourCusp.FirstWeakRegion
import MHDFourCusp.FormationDomain

/-!
# Compatible finite Sobolev data and the exact first horizontal section

One and the same limiting solution, approximating sequence and pair
of contact functions give the curved physical roof and the maximal
complete slab. This version uses the fixed example. The ingress
precision P₁ is retained separately from the final exponent P.
-/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory Regional RegularCost FullBoundary FiniteLimit
open FullAtlas (event)
open FullCover (Angles)
open PressureEnergy (Point)
open PressureRows (label D db)
open PressureWord (jet Q)
open PressureWord.Top.Joint.Fiber (Budget coreWidth pressureArgs physicalTrace tubeLow tubeHigh poleCost
  atLabel ContactGraph CenteredPencil Source)
open PressureWord.Top.Joint.Collar (fixedEigen)
open Linearized (timingData)
open CubeTrace (signedRealCubeRoot)
open Terminal.EntranceCell.OrderChoice (Setup)
open Terminal.EntranceCell.OrderChoice.Setup (pencilWidth pencilWidth_pos
  curvatureCost curvatureCost_pos limitTime limitPlace)
open MHDFourCusp.Cauchy (Admissible contacts OrderedEvents Joined)
open scoped ContDiff

theorem weak_first (k₀ : ℕ) :
    ∃ p : Setup, ∃ b : Family → Budget, ∃ n : ℕ, 15 ≤ n ∧ k₀ ≤ n ∧
    ∃ r₀ c : ℝ, c < r₀ ∧ Ball c ∧ MHDFourCusp.Cauchy.Neighborhood (Metric.ball rest r₀) ∧
    (∀ R : MHDFourCusp.Cauchy.Height, Admissible R → ∀ z (u : State), u ∈ Metric.ball rest r₀ →
      ∀ v : State, 1/128*‖v‖^2 ≤ metric u v v -
        ∑ j : Fin 3, fderiv ℝ (MHDFourCusp.Cauchy.top R) z (Divergence.dx j) *
          metric u (symbol j u v) v) ∧
    ∃ A H K L' : Family → ℝ,
    (∀ i, 0 < A i ∧ 0 < H i ∧ 0 < K i ∧ 0 < L' i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P P₁ : ℕ), 0 < F ∧ 0 < P ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d₀,
      p.cell N q ε F p₀ P₁ T U τ a x d₀ ∧ (∀ y, 2*ε^50 < T y) ∧
      ∀ J : Jets, Weak N J → Solenoidal J → sizeSq N J < ε^(2*P) →
      let η := representative (J [])
      (ContDiff ℝ (↑(N-2) : WithTop ℕ∞) η ∧ GraphStep.Periods η ∧
        (∀ z, Divergence.datumDiv η z = 0) ∧ η =ᵐ[volume] Sobolev.lift (J [])) ∧
      ∃ (v : Development (perturbedProblem ε η))
        (d : ∀ j : ℕ, Development (perturbedProblem ε (regularize j (J [])))),
      Greatest v ∧ v.dom = unionDom (perturbedProblem ε η) ∧ lowerDomain T ε ⊆ v.dom ∧
      (∀ j, Arrival N q F p₀ T U (d j) ∧ datumEnergy N (regularize j (J [])) ≤ sizeSq N J) ∧
      (∀ z ∈ lowerDomain T ε, MaterialPath.physicalDiv v z = 0 ∧
        v.sol z ∈ Metric.closedBall rest c ∧ Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → ContDiffAt ℝ (↑(N-4) : WithTop ℕ∞) v.sol z ∧
         (∀ α : PressureWord.Word, α.length ≤ N-4 →
           Tendsto (fun j => jet α (d j).sol z) along (𝓝 (jet α v.sol z))) ∧
         ∀ j ≤ N-4, ∀ β : Word j, ‖spaceJet β (v.sol-planeLift U) z‖ ≤ ε^q/2)) ∧
      ∃ (S : ℕ → Family → Angles → ℝ) (Y : ℕ → Family → Angles → Point),
      (∀ i y, |y-x i| ≤ (pencilWidth b i+1)*ε^6 → T y = τ i) ∧
      (∀ j i z, |label (Y j i z)-x i| ≤ ε^24) ∧
      (∀ i, ∃ cap ≥ (0:ℝ), ∀ j, let t₀ := τ i-ε^50
              ∃ (q₀ : PressureRows.Chart) (l u : Strip.Point 2) (ρ κ c' A' low hi : ℝ),
              0 < ρ ∧ l 0 = -ρ ∧ u 0 = ρ ∧
              (∀ a : Fin 2, l a.succ = 0) ∧ (∀ a : Fin 2, u a.succ = 2*Real.pi) ∧
              Source (d j) q₀ t₀ ε c' (curvatureCost i) A' l u ∧ q₀.e = (fixedEigen i).scaled ε ∧
              (∀ y : Icc l u, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ p.entranceCharge i*ε) ∧
              0 < low ∧ hi ≤ 2*ε^50 ∧ ContactGraph (d j) q₀ t₀ κ low hi (S j i) (Y j i) ∧
              (∃ h : CenteredPencil (d j) q₀ t₀ i ε κ (b i) l u (S j i) (Y j i),
                ∀ z, let t := h.trial z
                     MHD.PressureWord.Top.Joint.Cut.HighField l u t.q t.F ε t.T ((max 21 k₀)+7) cap) ∧
              (∀ y z, |label (Y j i y)-label (Y j i z)| ≤ ‖y-z‖) ∧
              (∀ y z, |S j i y-S j i z| ≤ ‖y-z‖)) ∧
      (∀ j i, let t := fun z => τ i-ε^50+S j i z
              let p' := fun z => label (Y j i z)
              ContDiff ℝ 11 t ∧ ContDiff ℝ 11 p' ∧
              ∀ z n, n ≤ 11 →
                ‖iteratedFDeriv ℝ n (fun y => t y-τ i) z‖ ≤ ε^16 ∧
                ‖iteratedFDeriv ℝ n (fun y => p' y-x i) z‖ ≤ ε^16) ∧
      let time := limitTime ε τ S
      let place := limitPlace Y
      let B := PlaneEndpoint.budget p.C+3
      let span := fun i z => time i z-(τ i-ε^50)
      let width := fun i => pencilWidth b i/64*ε^6
      let R := MHDFourCusp.Cauchy.CuspRoof.roof T (ε^50) width span place
      Admissible R ∧ ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2) ∧
      MHDFourCusp.Cauchy.under R ⊆ v.dom ∧ MHDFourCusp.Cauchy.face R ∩ frontier v.dom = contacts time place ∧
      MHDFourCusp.Cauchy.face R \ v.dom = contacts time place ∧ (∀ i z, R (place i z) z = time i z) ∧
      (∀ z ∈ MHDFourCusp.Cauchy.under R, v.sol z ∈ Metric.closedBall rest c ∧
        v.sol z ∈ oblique ∧ MaterialPath.physicalDiv v z = 0 ∧
        (0 < clock z → ContDiffAt ℝ 11 v.sol z ∧ Divergence.SolvesAt v.sol z ∧
          Divergence.divB v.sol z = 0) ∧
        ∀ w : State, 1/128*‖w‖^2 ≤ metric (v.sol z) w w -
          ∑ j : Fin 3, fderiv ℝ (MHDFourCusp.Cauchy.top R) z (Divergence.dx j) *
            metric (v.sol z) (symbol j (v.sol z) w) w) ∧
      OrderedEvents time place ∧
      (∃ t > (0:ℝ), Joined.Minimum time t ∧ (∀ i y, t = time i y → i = Family.rightFast) ∧
        IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ clock p → clock p < b → p ∈ v.dom} t ∧
        (∀ x y, (event t x y ∉ v.dom ↔ ∃ i, t = time i y ∧ x = place i y) ∧
          (event t x y ∉ v.dom ↔ t = time Family.rightFast y ∧ x = place Family.rightFast y) ∧
          (event t x y ∉ v.dom → event t x y ∈ frontier v.dom)) ∧
        ∀ z, 0 ≤ clock z → clock z ≤ t → z ∉ contacts time place →
          z ∈ v.dom ∧ MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c ∧
          Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z)) ∧
          (0 < clock z → ContDiffAt ℝ 5 v.sol z ∧
            Tendsto (fun j => fderiv ℝ (d j).sol z) along (𝓝 (fderiv ℝ v.sol z)) ∧
            ∀ α : PressureWord.Word, α.length ≤ 5 →
              Tendsto (fun j => jet α (d j).sol z) along (𝓝 (jet α v.sol z)))) ∧
      (∀ i : Family,
        let eT := fun y => time i y - (i.τ/ε + (timingData i).σ)
        let eX := fun y => place i y - (i.c*time i y + (timingData i).ξ)
        ContDiff ℝ 10 (time i) ∧ ContDiff ℝ 10 (place i) ∧
        (∀ j z, place i (Terminal.turn j z) = place i z) ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j eT z‖ ≤ B*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ B*ε) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖) ≤ 22*B*ε ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖ ≤ ε^16) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖) ≤ ε^2) ∧
      ∀ i, let t₀ := τ i-ε^50
            let X := x i
            let k := curvatureCost i
            let b := b i
            let A := A i
            let H := H i
            let K := K i
            let L' := L' i
            let S := fun j => S j i
            let Y := fun j => Y j i
            let time := time i
            let position := place i
            let w := coreWidth i k b.Δ*ε^6/32
            let e := (fixedEigen i).scaled ε
            0 < t₀ ∧
            (∀ a : Fin 2, Function.Periodic time (Pi.single a (2*Real.pi))) ∧
            (∀ y z, time y-time z ≤ 9/16*dist y z) ∧ 0 < w ∧
            ∀ z, time z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50) ∧
              Tendsto (fun j => t₀+S j z) along (𝓝 (time z)) ∧
              |position z-X| ≤ ε^24 ∧ Tendsto (fun j => label (Y j z)) along (𝓝 (position z)) ∧
              event (time z) (position z) z ∈ frontier v.dom ∧
              event (time z) (position z) z ∉ v.dom ∧
              Tendsto (fun t => e.ℓ (D db v.sol (event t (position z) z))) (𝓝[<] (time z)) atTop ∧
              Tendsto (fun t => ‖D db v.sol (event t (position z) z)‖) (𝓝[<] (time z)) atTop ∧
              (∀ t ∈ Ioo t₀ (time z), 1 ≤ poleCost (tubeLow i k) (tubeHigh i b) L' ε (time z-t) 0 *
                e.ℓ (D db v.sol (event t (position z) z))) ∧
              ∃ β : ℝ, ∃ Z : Q, β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
                ‖Z‖ ≤ b.B₀+2 ∧ Z.2.1.1 = 0 ∧
                dist (pressureArgs Z) (MHD.rest,0) ≤ ε^5+p.entranceCharge i*ε ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
                let R := ε • (fixedEigen i).vector (pressureArgs Z)
                (e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
                ∀ y, |y-position z| ≤ w/2 →
                  (∀ t ∈ Ico 0 (time z), let p := event t y z
                   p ∈ v.dom ∧ MaterialPath.physicalDiv v p = 0 ∧
                   v.sol p ∈ Metric.closedBall rest c ∧
                   Tendsto (fun j => (d j).sol p) along (𝓝 (v.sol p)) ∧
                   (0 < t → ContDiffAt ℝ 11 v.sol p ∧
                     Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ v.sol p)) ∧
                     ∀ α : PressureWord.Word, α.length ≤ 11 →
                       Tendsto (fun j => jet α (d j).sol p) along (𝓝 (jet α v.sol p)))) ∧
                  Tendsto (fun t => v.sol (event t y z)) (𝓝[<] (time z))
                    (𝓝 (physicalTrace v (time z) z y)) ∧
                  (∀ t ∈ Ioo t₀ (time z),
                    ‖v.sol (event t y z)-physicalTrace v (time z) z y‖^3 ≤ K*|t-time z|) ∧
                  ‖physicalTrace v (time z) z y - Z.1 -
                    ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-position z)) • R‖ ≤
                    A*ε*|y-position z|^(2/3:ℝ) := by
  obtain ⟨r₀,c,slack,ball,hood,space⟩ := MHDFourCusp.Cauchy.fixed_state_ball
  obtain ⟨p,b,n,hn,hk,A,H,K,L',positive,from_data⟩ := weak_four_full (max 21 k₀) ball
  refine ⟨p,b,n,hn,(le_max_right _ _).trans hk,r₀,c,slack,ball,hood,space,A,H,K,L',positive,?_⟩
  intro N hN q hq
  let i := Family.rightFast
  obtain ⟨F,p₀,P₁,hF,hP,solve⟩ := from_data N hN q hq
  obtain ⟨P₂,_,first⟩ := limit_slice (b i) (curvatureCost_pos i) (p.entranceCharge i)
    (by omega : 21 ≤ N) p.radius ball
  obtain ⟨B,m,L,r,_,_,hL,hg⟩ := regular_reference N p.radius
  refine ⟨F,p₀,max P₁ P₂,P₁,hF,hP.trans_le (le_max_left _ _),?_⟩
  filter_upwards [solve,first,hg,nearby_uniform ball.pos (L+8)] with ε full exactSlice plane range
  obtain ⟨T,U,τ,a,x,d₀,cell,floor,get⟩ := full
  refine ⟨T,U,τ,a,x,d₀,cell,floor,?_⟩
  intro J weak div small η
  have less (Q : ℕ) (h : Q ≤ max P₁ P₂) : sizeSq N J < ε^(2*Q) :=
    small.trans_le (pow_le_pow_of_le_one range.1.le range.2.1 (Nat.mul_le_mul_left 2 h))
  obtain ⟨initial,v,d,vg,union,subset,arr,old,S,Y,plate,deviation,pencils,prices,
    roof,smooth,inside,front,out,onGraph,ordered,angles,charts⟩ :=
      get J weak div (less _ (le_max_left _ _))
  refine ⟨initial,v,d,vg,union,subset,arr,old,S,Y,plate,deviation,pencils,prices,roof,smooth,inside,
    front,out,onGraph,?_,ordered,?_,angles,charts⟩
  · let time := limitTime ε τ S
    let place := limitPlace Y
    let width := fun j => pencilWidth b j/64*ε^6
    have he := range.1
    have wide (j) : 0 < width j := mul_pos (div_pos (pencilWidth_pos _ _) (by norm_num))
      (pow_pos he 6)
    have positiveSpan (j z) : τ j-ε^50 < time j z :=
      (lt_add_of_pos_right _ (half_pos (pow_pos he 50))).trans_le
        ((charts j).2.2.2.2 z).1.1
    have flat (j y z) (hy : |y-place j z| < width j) : T y = τ j := by
      apply plate j y
      apply (abs_sub_le y (place j z) (x j)).trans
      rw [add_mul,one_mul]
      refine add_le_add (hy.le.trans ?_) ((((charts j).2.2.2.2 z).2.2.1).trans
        (pow_le_pow_of_le_one he.le range.2.1 (show (6 : ℕ) ≤ 24 by decide)))
      exact mul_le_mul_of_nonneg_right
        (by linarith only [pencilWidth_pos b j] : pencilWidth b j/64 ≤ pencilWidth b j)
        (pow_nonneg he.le 6)
    have field := weak_region v he ball positiveSpan wide flat
      cell.ready.formation.endpoints.separation.time.injective (by
        intro z hz
        obtain ⟨zero,safe,_,h⟩ := old z hz
        exact ⟨zero,safe,fun ht => (h ht).1.of_le
          (by exact_mod_cast (show 11 ≤ N-4 by omega))⟩) (by
        intro j y z hy t ht
        obtain ⟨_,_,_,_,_,_,_,_,_,β,Z,_,_,_,_,_,_,cols⟩ := (charts j).2.2.2.2 z
        have eq : width j = coreWidth j (curvatureCost j) (b j).Δ*ε^6/32/2 := by
          dsimp only [width,pencilWidth]
          ring
        rw [eq] at hy
        obtain ⟨_,zero,safe,_,data⟩ := (cols y hy).1 t ht
        exact ⟨zero,safe,fun h => (data h).1⟩) inside
    intro z hz
    obtain ⟨safe,ob,zero,pde⟩ := field z hz
    exact ⟨safe,ob,zero,pde,space _ roof z _ (Metric.closedBall_subset_ball slack safe)⟩
  have ref := plane cell.ready
  have near := pow_le_pow_of_le_one range.1.le range.2.1 (show 2 ≤ q by omega)
  have hc : ε^q/2+L*ε ≤ c := by linarith only [range.1,range.2.2,near,sq_nonneg ε]
  have lower (z) (hz : z ∈ lowerDomain T ε) :=
    And.intro (old z hz).2.1 (old z hz).2.2.1
  have sector (z) := (charts i).2.2.2.2 z
  refine exactSlice (F := F) (p := p₀) (times := limitTime ε τ S) (places := limitPlace Y)
    (S := fun j => S j i) (Y := fun j => Y j i) (d := d) cell.ready hc hL.le ref floor
    ?_ initial.2.2.1 vg lower (charts i).1 ordered (angles i).1.continuous
    (fun z => (sector z).1) (charts i).2.1 (angles i).2.2.1 (charts i).2.2.1 ?_
    (fun z => (sector z).2.1) (fun z => (sector z).2.2.1) (fun z => (sector z).2.2.2.1)
    (fun z => ⟨(sector z).2.2.2.2.1,(sector z).2.2.2.2.2.1⟩)
  · intro j
    exact ⟨⟨regular_smooth j _,regular_periods j _⟩,
      ⟨(weak.data j).1,(arr j).2.trans (less _ (le_max_right _ _)).le⟩,
      weak.divergence (by omega) div j,(arr j).1⟩
  intro j
  obtain ⟨q₀,l,u,ρ,κ,c',A',_,_,hr,left,right,lo,up,src,row,init,_,_,_,pencil,price⟩ :=
    (pencils i).choose_spec.2 j
  exact ⟨q₀,l,u,ρ,κ,c',A',hr,left,right,lo,up,src,row,init,⟨pencil.choose⟩,price⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.weak_first
