import MHDFourCusp.FirstWeak
import MHDFourCusp.FormationFirst
import MHDFourCusp.MaterialC1

/-!
# Four physical incoming regions in one prescribed state ball

The smooth comparison problems and the unrestricted positive-pressure
problem supply the estimates. The final field, the roof, the first
complete slice, all four contact columns and the physical traces
belong to a single greatest development in the open state
neighborhood. The constraint and the conservative induction equation
hold on the entire development, including live points beyond the roof.
The data here are for the fixed example.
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

theorem formation_region (k₀ : ℕ) :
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
      let g := MHDFourCusp.Cauchy.initial ε (asDatum η)
      let W := Metric.ball rest r₀
      ∃ u : Development (MHDFourCusp.Cauchy.problem W g),
      Greatest u ∧ u.dom = unionDom (MHDFourCusp.Cauchy.problem W g) ∧
      u.sol = v.sol ∧ u.dom ⊆ v.dom ∧
      (∀ z ∈ u.dom, MaterialPath.physicalDiv u z = 0 ∧ (0 < clock z →
        ContDiffAt ℝ 1 u.sol z ∧ Divergence.SolvesAt u.sol z ∧ Divergence.divB u.sol z = 0 ∧
        (∀ k, MHD.physical (u.sol z) (fderiv ℝ u.sol z Divergence.dt)
          (Divergence.spatial u.sol z) k = 0) ∧
        (∀ i : Fin 3, Divergence.D Divergence.dt (Divergence.field u.sol (mag i)) z +
          Divergence.fluxDiv u.sol i z = 0))) ∧
      Admissible R ∧ ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2) ∧
      MHDFourCusp.Cauchy.under R ⊆ u.dom ∧ MHDFourCusp.Cauchy.face R ∩ frontier u.dom = contacts time place ∧
      MHDFourCusp.Cauchy.face R \ u.dom = contacts time place ∧ (∀ i z, R (place i z) z = time i z) ∧
      (∀ z ∈ MHDFourCusp.Cauchy.under R, u.sol z ∈ Metric.closedBall rest c ∧
        u.sol z ∈ oblique ∧ MaterialPath.physicalDiv u z = 0 ∧
        (0 < clock z → ContDiffAt ℝ 11 u.sol z ∧ Divergence.SolvesAt u.sol z ∧
          Divergence.divB u.sol z = 0) ∧
        ∀ w : State, 1/128*‖w‖^2 ≤ metric (u.sol z) w w -
          ∑ j : Fin 3, fderiv ℝ (MHDFourCusp.Cauchy.top R) z (Divergence.dx j) *
            metric (u.sol z) (symbol j (u.sol z) w) w) ∧
      OrderedEvents time place ∧
      (∃ t > (0:ℝ), Joined.Minimum time t ∧ (∀ i y, t = time i y → i = Family.rightFast) ∧
        IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ clock p → clock p < b → p ∈ u.dom} t ∧
        (∀ x y, (event t x y ∉ u.dom ↔ ∃ i, t = time i y ∧ x = place i y) ∧
          (event t x y ∉ u.dom ↔ t = time Family.rightFast y ∧ x = place Family.rightFast y) ∧
          (event t x y ∉ u.dom → event t x y ∈ frontier u.dom)) ∧
        ∀ z, 0 ≤ clock z → clock z ≤ t → z ∉ contacts time place →
          z ∈ u.dom ∧ MaterialPath.physicalDiv u z = 0 ∧ u.sol z ∈ Metric.closedBall rest c ∧
          Tendsto (fun j => (d j).sol z) along (𝓝 (u.sol z)) ∧
          (0 < clock z → ContDiffAt ℝ 5 u.sol z ∧
            Tendsto (fun j => fderiv ℝ (d j).sol z) along (𝓝 (fderiv ℝ u.sol z)) ∧
            ∀ α : PressureWord.Word, α.length ≤ 5 →
              Tendsto (fun j => jet α (d j).sol z) along (𝓝 (jet α u.sol z)))) ∧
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
              event (time z) (position z) z ∈ frontier u.dom ∧
              event (time z) (position z) z ∉ u.dom ∧
              Tendsto (fun t => e.ℓ (D db u.sol (event t (position z) z))) (𝓝[<] (time z)) atTop ∧
              Tendsto (fun t => ‖D db u.sol (event t (position z) z)‖) (𝓝[<] (time z)) atTop ∧
              (∀ t ∈ Ioo t₀ (time z), 1 ≤ poleCost (tubeLow i k) (tubeHigh i b) L' ε (time z-t) 0 *
                e.ℓ (D db u.sol (event t (position z) z))) ∧
              ∃ β : ℝ, ∃ Z : Q, β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
                ‖Z‖ ≤ b.B₀+2 ∧ Z.2.1.1 = 0 ∧
                dist (pressureArgs Z) (MHD.rest,0) ≤ ε^5+p.entranceCharge i*ε ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
                let R := ε • (fixedEigen i).vector (pressureArgs Z)
                (e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
                ∀ y, |y-position z| ≤ w/2 →
                  (∀ t ∈ Ico 0 (time z), let p := event t y z
                   p ∈ u.dom ∧ MaterialPath.physicalDiv u p = 0 ∧
                   u.sol p ∈ Metric.closedBall rest c ∧
                   Tendsto (fun j => (d j).sol p) along (𝓝 (u.sol p)) ∧
                   (0 < t → ContDiffAt ℝ 11 u.sol p ∧
                     Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ u.sol p)) ∧
                     ∀ α : PressureWord.Word, α.length ≤ 11 →
                       Tendsto (fun j => jet α (d j).sol p) along (𝓝 (jet α u.sol p)))) ∧
                  Tendsto (fun t => u.sol (event t y z)) (𝓝[<] (time z))
                    (𝓝 (physicalTrace u (time z) z y)) ∧
                  (∀ t ∈ Ioo t₀ (time z),
                    ‖u.sol (event t y z)-physicalTrace u (time z) z y‖^3 ≤ K*|t-time z|) ∧
                  ‖physicalTrace u (time z) z y - Z.1 -
                    ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-position z)) • R‖ ≤
                    A*ε*|y-position z|^(2/3:ℝ) := by
  obtain ⟨p,b,n,hn,hk,r₀,c,slack,ball,hood,space,A,H,K,L',positive,all⟩ := weak_first k₀
  refine ⟨p,b,n,hn,hk,r₀,c,slack,ball,hood,space,A,H,K,L',positive,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P,P₁,hF,hP,solve⟩ := all N hN q hq
  obtain ⟨B,m,L,r,_,_,hL,hg⟩ := regular_reference N p.radius
  have limits := eventually_all.mpr fun i =>
    columns_with_cover (b i) i (curvatureCost_pos i) (p.entranceCharge i) ball
  refine ⟨F,p₀,P,P₁,hF,hP,?_⟩
  filter_upwards [solve,limits,hg,nearby_uniform ball.pos (L+8)] with ε full cover plane range
  obtain ⟨T,U,τ,a,x,d₀,cell,floor,get⟩ := full
  refine ⟨T,U,τ,a,x,d₀,cell,floor,?_⟩
  intro J weak div small η
  obtain ⟨initial,v,d,vg,union,subset,arr,old,S,Y,plate,dev,pencils,prices,roof,smooth,inside,
    front,out,onGraph,field,ordered,first,angles,charts⟩ := get J weak div small
  refine ⟨initial,v,d,vg,union,subset,arr,old,S,Y,plate,dev,pencils,prices,?_⟩
  intro time place B' span width R g W
  obtain ⟨u,ug,ud,us,sub,lower,edge,missing,grow⟩ :=
    MHDFourCusp.Cauchy.same_domain (u := v) slack hood vg roof inside (fun z hz => (field z hz).1) out
  have h₀ : ∀ z, Divergence.datumDiv (MaterialPath.datum g) z = 0 := by
    have hd : ∀ z, Divergence.datumDiv (MaterialPath.datum (asDatum η)) z = 0 := by
      rw [unwrap]
      exact initial.2.2.1
    exact fun z => (MaterialPath.initial_divergence_eq (ε := ε) (ξ := asDatum η) u z).trans (hd z)
  refine ⟨u,ug,ud,us,sub,MaterialPath.physical_C1 u hood.pressure h₀,
    roof,smooth,lower,edge,missing,onGraph,?_,ordered,?_,angles,?_⟩
  · simpa only [MaterialPath.physicalDiv,us] using field
  · obtain ⟨t,ht,minimum,only,big,hits,valid⟩ := first
    obtain ⟨endSlab,eq,slice⟩ := MHDFourCusp.Cauchy.same_first slack hood ug sub ht minimum big
      (fun x y => (hits x y).1) (fun z hz late miss =>
        ⟨(valid z hz late miss).1,(valid z hz late miss).2.2.1⟩)
    refine ⟨t,ht,minimum,only,endSlab,?_,?_⟩
    · intro x y
      have stamp := FullAtlas.time_event t x y
      have iff := eq _ (ht.le.trans_eq stamp.symm) stamp.le
      exact ⟨(slice x y).1,(not_congr iff).trans (hits x y).2.1,(slice x y).2⟩
    intro z hz late miss
    obtain ⟨mem,data⟩ := valid z hz late miss
    refine ⟨(eq z hz late).mpr mem,?_⟩
    simpa only [MaterialPath.physicalDiv,us] using data
  have ref := plane cell.ready
  have near := pow_le_pow_of_le_one range.1.le range.2.1 (show 2 ≤ q by omega)
  have hc : ε^q/2+L*ε ≤ c := by linarith only [range.1,range.2.2,near,sq_nonneg ε]
  intro i t₀ X k b' A' H' K' L'' S' Y' tm position w e
  obtain ⟨start,per,lip,wide,read⟩ := charts i
  have col := cover i (t₀ := t₀) (X := X) (S := S') (Y := Y') cell.ready range.2.1 hc hL.le ref
    (by omega) (fun j => (arr j).1) initial.2.2.1 vg
    (fun z hz => ⟨(old z hz).2.1,(old z hz).2.2.1⟩) start
    (fun y hy => (plate i y (hy.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (pow_nonneg range.1.le 6)))).trans (sub_add_cancel _ _).symm)
    (fun j => dev j i) (by
      intro j
      obtain ⟨q₀,l,h,ρ,κ,c',fee,a',b',hr,left,right,lo,hi,src,row,init,low,up,graph,has,_⟩ :=
        (pencils i).choose_spec.2 j
      exact ⟨q₀,l,h,ρ,κ,c',fee,a',b',hr,left,right,lo,hi,src,row,init,low,up,graph,⟨has.choose⟩⟩)
  refine ⟨start,per,lip,wide,?_⟩
  intro z
  have contact : event (tm z) (position z) z ∈ contacts time place := ⟨i,z,rfl⟩
  have boundary := (show event (tm z) (position z) z ∈
      MHDFourCusp.Cauchy.face R ∩ frontier u.dom from edge.symm ▸ contact).2
  obtain ⟨ht,ct,hx,cx,_,notin,pole,blow,cost,β,Z,beta,normZ,zero,state,slope,vector,cols⟩ := read z
  refine ⟨ht,ct,hx,cx,boundary,fun mem => notin (sub mem),by rw [us]; exact pole,
    by rw [us]; exact blow,by rw [us]; exact cost,β,Z,beta,normZ,zero,state,slope,vector,?_⟩
  intro y hy
  obtain ⟨actual,trace⟩ := cols y hy
  refine ⟨?_,?_⟩
  · intro t ht p
    obtain ⟨_,data⟩ := actual t ht
    obtain ⟨height,adm,point,below,values⟩ := ((col.2.2.2 z).2.2.2.2 y hy t ht).1
    refine ⟨grow height adm below values point,?_⟩
    simpa only [MaterialPath.physicalDiv,us] using data
  simpa only [physicalTrace,us] using trace

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.formation_region
