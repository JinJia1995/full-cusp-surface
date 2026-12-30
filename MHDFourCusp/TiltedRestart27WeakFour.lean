import MHDFourCusp.TiltedRestart27Family
import MHDFourCusp.TiltedRestart27Surface
import MHDFourCusp.TiltedRestart27WeakRoof
import MHDFourCusp.TiltedRestart27SignLimit
import MHDFourCusp.TiltedRestart27Classical
import MHDFourCusp.TiltedRestart27HighLimit

/-!
# The four physical contact surfaces from the compatible Sobolev ball

Both approximation and all local compactness arguments use one fixed
sequence of solenoidal regularizations. The greatest development is
constructed from its limiting initial datum before choosing either a
family or a transverse point. The angular rates, spacelike roof and
signed physical traces all use those same four contact functions.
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
open Terminal.EntranceCell.OrderChoice.Setup (measurements pencilWidth pencilWidth_pos
  curvatureCost curvatureCost_pos limitTime limitPlace regular_surfaces)
open MHDFourCusp.Cauchy (Admissible contacts OrderedEvents)
open scoped ContDiff

private theorem unit_prices {T X : Angles → ℝ} {t₀ τ x ε : ℝ}
    (he : ε ∈ Ioc 0 1) (st : ContDiff ℝ 11 (fun y => t₀+T y)) (sx : ContDiff ℝ 11 X)
    (fee : ∀ z n, n ≤ 11 →
      ‖iteratedFDeriv ℝ n (fun y => t₀+T y-τ) z‖ ≤ ε^16 ∧
      ‖iteratedFDeriv ℝ n (fun y => X y-x) z‖ ≤ ε^16) :
    (∀ y z, |X y-X z| ≤ ‖y-z‖) ∧ (∀ y z, |T y-T z| ≤ ‖y-z‖) := by
  have lip (f : Angles → ℝ) (b : ℝ) (smooth : ContDiff ℝ 11 f)
      (bound : ∀ z, ‖iteratedFDeriv ℝ 1 (fun y => f y-b) z‖ ≤ ε^16)
      (y z : Angles) : |f y-f z| ≤ ‖y-z‖ := by
    have cost (v) : ‖fderiv ℝ f v‖ ≤ 1 := by
      have h := bound v
      rw [show 1 = 0+1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero,
        fderiv_sub_const] at h
      exact h.trans (pow_le_one₀ he.1.le he.2)
    simpa only [one_mul] using MHDFourCusp.Cauchy.CuspRoof.price_of_deriv
      (smooth.of_le (by decide)) cost y z
  refine ⟨lip X x sx (fun z => (fee z 1 (by decide)).2),?_⟩
  intro y z
  simpa only [add_sub_add_left_eq_sub] using lip (fun y => t₀+T y) τ st
    (fun v => (fee v 1 (by decide)).1) y z

theorem weak_four_full (k₀ : ℕ) {c : ℝ} (ball : Ball c) :
    ∃ p : Setup, ∃ b : Family → Budget, ∃ n : ℕ, 15 ≤ n ∧ k₀ ≤ n ∧
    ∃ A H K L' : Family → ℝ,
    (∀ i, 0 < A i ∧ 0 < H i ∧ 0 < K i ∧ 0 < L' i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d₀,
      p.cell N q ε F p₀ P T U τ a x d₀ ∧ (∀ y, 2*ε^50 < T y) ∧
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
                     MHD.PressureWord.Top.Joint.Cut.HighField l u t.q t.F ε t.T (k₀+7) cap) ∧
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
      OrderedEvents time place ∧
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
  obtain ⟨p,b,n,hn,hk,all⟩ := measurements k₀
  let W := fun i => pencilWidth b i/64
  have hw (i) : 0 < W i := div_pos (pencilWidth_pos b i) (by norm_num)
  choose A H K L' hA hH hK hL' signed using
    fun i => signed_limit (b i) i (curvatureCost_pos i) (p.entranceCharge i) ball
  refine ⟨p,b,n,hn,hk,A,H,K,L',fun i => ⟨hA i,hH i,hK i,hL' i⟩,?_⟩
  intro N hN q hq
  obtain ⟨B,m,L,r,_,_,hL,hg⟩ := regular_reference N p.radius
  obtain ⟨F,p₀,P,hF,hP,h⟩ := all N hN q hq
  refine ⟨F,p₀,P,hF,hP,?_⟩
  filter_upwards [h,hg,nearby_uniform ball.pos (L+8),eventually_all.mpr signed,
    regular_surfaces p.C,weak_roof W hw] with ε raw plane range read surface roof
  obtain ⟨T,U,τ,a,x,d₀,cap,hcap,cell,floor,get⟩ := raw
  refine ⟨T,U,τ,a,x,d₀,cell,floor,?_⟩
  intro J weak div small η
  obtain ⟨hf,hg,hd,he,-,_⟩ := weak.canonical (r := N-2) (by omega) (by omega) div
  refine ⟨⟨hf,hg,hd,he⟩,?_⟩
  choose d arr S Y measured using fun j => get (regularize j (J []))
    ⟨regular_smooth j _,regular_periods j _⟩
    ⟨(weak.data j).1,(weak.data j).2.trans small.le⟩ (weak.divergence (by omega) div j)
  have ref := plane cell.ready
  have near := pow_le_pow_of_le_one range.1.le range.2.1 (show 2 ≤ q by omega)
  have hc : ε^q/2+L*ε ≤ c := by linarith only [range.1,range.2.2,near,sq_nonneg ε]
  obtain ⟨v,vg,union,old,limit⟩ := classical_limit cell.ready range.2.1 ball hc hL.le
    ref (by omega) arr (fun z => (weak.uniform (α := []) (by simp; omega)).tendsto_at z) hd
  have inside (z) (hz : z ∈ lowerDomain T ε) := (limit z hz).2.2.1
  have high := on_interior (k := N-4) cell.ready range.2.1 ball hc hL.le
    ref (by omega) arr inside
  refine ⟨v,d,vg,union,old,fun j => ⟨arr j,(weak.data j).2⟩,
    fun z hz => ⟨(limit z hz).1,(limit z hz).2.1,inside z hz,high z hz⟩,S,Y,
      fun i => (measured 0 i).2.1,fun j i => (measured j i).2.2.1,
      ?_,fun j i => ⟨(measured j i).2.2.2.2.1,(measured j i).2.2.2.2.2.1,
        (measured j i).2.2.2.2.2.2.1⟩,?_⟩
  · intro i
    refine ⟨cap i,hcap i,?_⟩
    intro j t₀
    obtain ⟨_,_,_,_,st,sx,fee,q₀,l,u,ρ,κ,c',A',lo,hi,hr,left,right,low,up,
      src,row,init,hlo,hhi,graph,pencil⟩ := measured j i
    exact ⟨q₀,l,u,ρ,κ,c',A',lo,hi,hr,left,right,low,up,src,row,init,hlo,hhi,graph,pencil,
      unit_prices (T := S j i) (X := fun z => label (Y j i z)) (t₀ := t₀)
        (τ := τ i) (x := x i) ⟨range.1,range.2.1⟩ st sx fee⟩
  intro time place B' span width R
  obtain ⟨ordered,angles⟩ := surface (S := S) (Y := Y) cell.ready (fun j i =>
    ⟨(measured j i).2.2.2.1,(measured j i).2.2.2.2.1,
      (measured j i).2.2.2.2.2.1,(measured j i).2.2.2.2.2.2.1⟩)
  have plate (i) := (measured 0 i).2.1
  have seen (i) := read i (t₀ := τ i-ε^50) (X := x i) (S := fun j => S j i)
    (Y := fun j => Y j i) cell.ready range.2.1 hc hL.le ref (by omega) arr hd vg
    (fun z hz => ⟨(limit z hz).2.1,inside z hz⟩) (measured 0 i).1
    (fun y hy => (plate i y (hy.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (pow_nonneg range.1.le 6)))).trans
        (sub_add_cancel _ _).symm)
    (fun j => (measured j i).2.2.1) (by
      intro j
      obtain ⟨q,l,u,r,κ,c',a',lo,hi,hr,left,right,low,up,src,row,init,hlo,hhi,graph,h,_⟩ :=
        (measured j i).2.2.2.2.2.2.2
      exact ⟨q,l,u,r,κ,c',a',lo,hi,hr,left,right,low,up,src,row,init,hlo,hhi,graph,⟨h⟩⟩)
  have medium (i) : W i+1 ≤ pencilWidth b i+1 := by
    unfold W
    linarith only [pencilWidth_pos b i]
  have sector (i z) := (seen i).2.2.2 z
  have chart := roof (time := time) (place := place) cell.ready floor old
    (fun i y hy => plate i y (hy.trans (mul_le_mul_of_nonneg_right
      (medium i) (pow_nonneg range.1.le 6))))
    (fun i => ⟨(angles i).1,(angles i).2.1,(seen i).1,(angles i).2.2.1,
      fun z => (angles i).2.2.2.2.2.1 z 1 (by decide)⟩) (by
      intro i z
      obtain ⟨ht,_,hx,_,front,out,_,_,_,β,Z,_,_,_,_,_,_,cols⟩ := sector i z
      refine ⟨ht,hx,front,out,?_⟩
      intro y hy t ht
      have eq : W i*ε^6 = coreWidth i (curvatureCost i) (b i).Δ*ε^6/32/2 := by
        dsimp only [W,pencilWidth]
        ring
      rw [eq] at hy
      exact ((cols y hy).1 t ht).1)
  obtain ⟨ad,sm,under,front,exclude,center⟩ := chart
  exact ⟨ad,sm,under,front,exclude,center,ordered,angles,fun i => ⟨(measured 0 i).1,seen i⟩⟩

theorem weak_four (k₀ : ℕ) :
    ∃ p : Setup, ∃ b : Family → Budget, ∃ n : ℕ, 15 ≤ n ∧ k₀ ≤ n ∧
    ∃ c : ℝ, Ball c ∧ ∃ A H K L' : Family → ℝ,
    (∀ i, 0 < A i ∧ 0 < H i ∧ 0 < K i ∧ 0 < L' i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d₀,
      p.cell N q ε F p₀ P T U τ a x d₀ ∧ (∀ y, 2*ε^50 < T y) ∧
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
      (∀ i, ∃ cap ≥ (0:ℝ), ∀ j, let t₀ := τ i-ε^50
              ∃ (q₀ : PressureRows.Chart) (l u : Strip.Point 2) (ρ κ c' A' low hi : ℝ),
              0 < ρ ∧ l 0 = -ρ ∧ u 0 = ρ ∧
              (∀ a : Fin 2, l a.succ = 0) ∧ (∀ a : Fin 2, u a.succ = 2*Real.pi) ∧
              Source (d j) q₀ t₀ ε c' (curvatureCost i) A' l u ∧ q₀.e = (fixedEigen i).scaled ε ∧
              (∀ y : Icc l u, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ p.entranceCharge i*ε) ∧
              0 < low ∧ hi ≤ 2*ε^50 ∧ ContactGraph (d j) q₀ t₀ κ low hi (S j i) (Y j i) ∧
              (∃ h : CenteredPencil (d j) q₀ t₀ i ε κ (b i) l u (S j i) (Y j i),
                ∀ z, let t := h.trial z
                     MHD.PressureWord.Top.Joint.Cut.HighField l u t.q t.F ε t.T (k₀+7) cap) ∧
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
      OrderedEvents time place ∧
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
  obtain ⟨c,ball⟩ := exists_ball
  obtain ⟨p,b,n,hn,hk,A,H,K,L',pos,family⟩ := weak_four_full k₀ ball
  refine ⟨p,b,n,hn,hk,c,ball,A,H,K,L',pos,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P,hF,hP,solve⟩ := family N hN q hq
  refine ⟨F,p₀,P,hF,hP,?_⟩
  filter_upwards [solve] with ε full
  obtain ⟨T,U,τ,a,x,d₀,cell,floor,get⟩ := full
  refine ⟨T,U,τ,a,x,d₀,cell,floor,?_⟩
  intro J weak div small η
  obtain ⟨data,v,d,vg,union,subset,arr,old,S,Y,_,_,rest⟩ := get J weak div small
  exact ⟨data,v,d,vg,union,subset,arr,old,S,Y,rest⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.weak_four
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.weak_four_full
