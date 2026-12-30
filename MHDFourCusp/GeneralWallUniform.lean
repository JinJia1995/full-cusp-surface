import MHDFourCusp.TiltedRestart27Uniform
import MHDFourCusp.GeneralWallCore
import MHDFourCusp.GeneralWallFibre

/-!
# Uniform restart from the paid energy at a variable state
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullBoundary
open Cartesian (time spaceProj)
open FullAtlas (Y)
open PressureRows (Chart db dy Axis)
open Divergence (dt)
open PressureWord (Word jet Smooth state)
open PressureWord.Ordinary.CoreTrace (clockMap)
open PressureWord.Top (Cell cutMinimum)
open PressureWord.Top.Joint (Cut PaidSlice)
open PressureWord.Recovery.Product (pulledPositionJet)
open PressureWord.Top.Joint.Collar (Interior foot)
open Terminal.EntranceCell (Radius branch signed)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 180000

theorem uniform_restart_at (L κ ρ A D C : ℝ)
    (hL : 0 ≤ L) (hκ : 0 < κ) (hρ : 0 < ρ) (hκρ : κ ≤ ρ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {U : State} {S₀ : Set State} {datum : Cauchy.Datum}
      (_room : Centered.Room U S₀ ρ)
      (u : Development (Cauchy.problem S₀ datum)) (_hu : Greatest u)
      (q : Chart) (k : Cut) (b : PressureEnergy.Box) (t₀ c l r η m T : ℝ),
      0 < t₀ → 0 < T → T ≤ 2*ε^50 → η ≤ ρ → 0 < m → 16 ≤ k.N →
      b.lo 0 < b.hi 0 → (∀ i : Fin 2, b.lo i.succ = 0) →
      (∀ i : Fin 2, b.hi i.succ = 2*Real.pi) →
      (∀ p ∈ u.dom, q.u p = u.sol p) → ‖k.q.e.ℓ‖ ≤ L / ε →
      Centered.Branch U k.q.e κ →
      k.t = Cartesian.time 2 → k.d₀ = t₀ • dt →
      ContDiff ℝ ∞ k.g → (∀ s z, k.g (event s z) = k.g (event 0 z)) →
      (∀ p (h : ℝ), k.g (p+h • db) = k.g p) →
      let f := fun x => k.g (event 0 x)
      ContDiff ℝ ∞ f → HeightPeriods f →
      (∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2) →
      (∀ z : Cell b, dist (q.args (event t₀ z)) (U,0) ≤ C*ε) →
      (∀ s ∈ Ico 0 T, m ≤ cutMinimum b (k.q.J ∘ k.F) s) →
      (∀ s ∈ Ico 0 T, ∀ z : Cell b, ∀ᶠ x in 𝓝 (event s z), Smooth k.q (k.F x)) →
      (∃ E : ℝ, ∀ s ∈ Ico 0 T,
        PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state k.q ∘ k.F)
          (pulledPositionJet k.q k.F) k.N ε E s) →
      (∀ s ∈ Ico 0 T, ∀ z : Cell b,
        let p := k.F (event s z)
        k.q.graph p ∈ u.dom ∧ k.q.u =ᶠ[𝓝 (k.q.graph p)] u.sol ∧
        k.q.e.ℓ (k.q.U p) = z.val 0+c ∧ k.q.J p ≤ 1 ∧
        ‖state k.q p - state q (event t₀ z)‖ ≤ ε^5) →
      (∀ y : Y 2, (∀ i, y i ∈ Icc 0 (2*Real.pi)) →
        ∀ v w, (v = b.lo 0 ∧ w = l) ∨ (v = b.hi 0 ∧ w = r) →
        |q.Φ (FullAtlas.event t₀ v y)-w| ≤ D*ε^26 ∧
        (∀ s ∈ Ico 0 T, |k.q.Φ (k.F (event s (normalPoint v y))) -
          q.Φ (FullAtlas.event t₀ v y)| ≤ D*ε^41) ∧
        Interior u q.u t₀ (ε^8/4) (6*ε^50) ε A (2*k.N+1) (foot q t₀ (Fin.cases v y)) ∧
        ∀ p, t₀ ≤ time 2 p → time 2 p-t₀ ≤ 6*ε^50 →
          ‖spaceProj 2 p-foot q t₀ (Fin.cases v y)‖ ≤ ε^8/4 → q.u p ∈ Metric.ball U η) →
      ∃ τ > (0:ℝ), ∀ s ∈ Ico 0 T, ∀ y : Y 2, (∀ i, y i ∈ Icc 0 (2*Real.pi)) →
        let v := k.g (event 0 (normalPoint 0 y))
        let t := t₀+s*v
        SectionAt U k.q u.sol t y (b.lo 0) (b.hi 0) c l r (sideWidth ε) κ ε ∧
        (∀ x ∈ Icc (l-ε^20) (r+ε^20), FullAtlas.event t x y ∈ u.dom) ∧
        ∀ h ∈ Ioc 0 τ, ∀ z ∈ Icc (b.lo 0) (b.hi 0),
          let t' := t₀+(s+h)*v
          PressureFibre u.dom u.sol k.q.e c (l-ε^20) (r+ε^20) (z+c)
            (fun x => FullAtlas.event t' x y) (FullAtlas.event t' z y) := by
  filter_upwards [section_family_at L A D κ ρ C hL hA hD hκ hρ hκρ,
    self_mem_nhdsWithin] with ε build he
  change 0 < ε at he
  intro U S₀ datum room u hu q k b t₀ c l r η m T ht₀ hT cap hη hm hN width hlo hhi agree row spec
    timeEq baseEq hg fixed normal f hf per slope start floor near mass live ends
  have hF : clockMap t₀ k.g = k.F := by rw [Cut.F,timeEq,baseEq]; rfl
  obtain ⟨ha,R,S,H₀,hH₀,shape,words,G,link,sharp,flags⟩ :=
    build room u q k.q b t₀ c l r η m T (2*k.N+1) k.g ht₀ hT cap hη (by omega)
      width hlo hhi agree row hg fixed normal hf per slope start
      (by rw [hF]; exact floor)
      (by
        rw [hF]
        exact fun s hs z => ⟨(near s hs z).self_of_nhds,live s hs z⟩)
      (by rw [hF]; exact ends)
  have ht : k.t dt = 1 := by rw [timeEq]; simp [Cartesian.time,dt,Cartesian.e]
  have hb : k.t db = 0 := by
    rw [timeEq]
    change Cartesian.time 2 (Cartesian.e (some 0)) = 0
    simp [Cartesian.time,Cartesian.e]
  have hy (j : Axis) : k.t (dy j) = 0 := by
    rw [timeEq]
    change Cartesian.time 2 (Cartesian.e (some j.succ)) = 0
    simp [Cartesian.time,Cartesian.e]
  obtain ⟨E,paid⟩ := mass
  have energy := G.oldCoreEnergy_of_paid (k := k) (T := T) (ε := ε) hm width hN ht hb hy
    (fun i => (link i).1) (fun i => by rw [(link i).2.1]; exact baseEq)
    (fun i => (link i).2.2.1) (fun i => by rw [(link i).2.2.2]; exact i.property)
    near paid
  let W := sideWidth ε
  have hW : 0 < W := by unfold W sideWidth; positivity
  let a := (r-l)/2+W/4+W/4
  let b' := (r-l)/2+W
  have hab : a < b' := by unfold a b'; linarith only [hW]
  have band : Icc ((l+r)/2-b') ((l+r)/2+b') ⊆ Icc (l-W) (r+W) := by
    intro x hx
    unfold b' at hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨τ,hτ,restart⟩ := centered_pressure_fibre room u hu b ((l+r)/2) a b' (ε^50) H₀ (A/ε^48)
    l r W m ha hab (by positivity) hH₀ (by positivity) hW hm band R S shape words G
    sharp k.N _ _ _ energy k.q.e κ spec hκ he
  refine ⟨τ,hτ,?_⟩
  intro s hs y hy v t
  let i : ↥(Ico (0:ℝ) T) := ⟨s,hs⟩
  obtain ⟨cut,flat⟩ := flags i y hy
  have size := (slope (normalPoint 0 y)).1
  have hv : v ∈ Ioc 0 2 :=
    ⟨(by norm_num : (0:ℝ) < 1/2).trans_le size.1,size.2.trans (by norm_num)⟩
  have h := restart i y hy v c
  rw [(link i).1,(link i).2.1,(link i).2.2.2] at h
  refine ⟨cut,?_⟩
  exact h rfl hv.1 hv.2 cut flat

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.uniform_restart_at
