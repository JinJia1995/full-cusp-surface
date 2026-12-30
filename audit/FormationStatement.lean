import MHDFourCusp

/-!
# Direct checks of the statements in Theorem 1.1

This file only imports the project root. It uses every sufficiently high
Sobolev order and spells out conclusions for each element of the
open ball. The order, plane reference, roof, first slice and derivative
limits use the same witnesses throughout. PhysicalChart ties the trace
and the derivative coefficient to the one-sided derivatives in the
incoming chart. No pressure chart, clock estimate, continuation or
solution is supplied as an input.

Run with 'lake env lean audit/FormationStatement.lean'.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
noncomputable section
namespace MHDFourCusp.MHD.General.StatementAudit
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (Height SurfaceData top under face contacts)
open CartesianEnergy.Sobolev (H representative embed surface normTen)
open CartesianEnergy.FiniteLimit (BranchFamily)
open Comparison (IncomingSurface TraceEstimate GradientEstimate SharpTrace residue_rank)
open PressureWord.Top.Joint.Fiber (angularGradient physicalTrace)
open PressureWord.Top.Joint.Fiber.Wave.Signed (residue covector numerator derivative physicalColumn)
open PressureWord.Top.Joint.Fiber.Wave (length)
open PressureRows (db)
open scoped ContDiff

private theorem sum_ten {U V : Angles → ℝ} {ε : ℝ}
    (bounds : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
        ‖iteratedFDeriv ℝ j U z‖ ≤ ε^16 ∧ ‖iteratedFDeriv ℝ j V z‖ ≤ ε^16) :
    normTen U + normTen V ≤ 22*ε^16 := by
  unfold normTen
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ Finset.range 11, (ε^16 + ε^16) := by
      apply Finset.sum_le_sum
      intro j hj
      have le := Finset.mem_range_succ_iff.mp hj
      exact add_le_add (ciSup_le fun z => (bounds z j le).1)
        (ciSup_le fun z => (bounds z j le).2)
    _ = 22*ε^16 := by simp; ring

private theorem fixed_profile (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16 + 11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
      ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ τ a x l G H₀ U,
      PlaneResult 1 profile ε ρ d Linearized.timingData τ a x l G H₀ U ∧
      ∀ Z : H N, ‖Z‖ < ε^P →
      let ξ := representative (embed N Z)
      ∃ v : Development (Cauchy.problem (Metric.ball (background 1) ρ)
          (cauchyDatum 1 profile ε ξ)),
        Greatest v ∧ Slab.Physical v ∧
        (∀ s z, v.sol (event 0 s z) = background 1 + ε • profile s +
          ξ (Cartesian.joinSpace 2 (s,z))) ∧
      ∃ (T X : SurfaceData) (R : Height) (t : ℝ),
        -- (i) The same uniformly spacelike graph covers all four surfaces.
        (∀ z, ∀ u ∈ Metric.ball (background 1) ρ, ∀ w : State,
          1/128 * ‖w‖^2 ≤ metric u w w -
            ∑ j : Fin 3, fderiv ℝ (top R) z (Divergence.dx j) * metric u (symbol j u w) w) ∧
        under R ⊆ v.dom ∧ face R ∩ frontier v.dom = contacts T X ∧
        face R \ v.dom = contacts T X ∧
        (∀ z ∈ under R ∪ (face R \ contacts T X),
          z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background 1) (ρ/2) ∧
            (0 < Cartesian.time 2 z → ContDiffAt ℝ 11 v.sol z)) ∧
        (∀ i j : Family, i.index < j.index → ∀ y z, 2*|T i y - T j z| < X j z - X i y) ∧
        Pairwise (fun i j => Disjoint (surface T X i) (surface T X j)) ∧
        ContDiff ℝ (max m 16+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        -- (ii) These are extrema over independent transverse coordinates.
        (⨆ z, T .rightFast z) < (⨅ z, T .rightSlow z) ∧
        (⨆ z, T .rightSlow z) < (⨅ z, T .leftSlow z) ∧
        (⨆ z, T .leftSlow z) < (⨅ z, T .leftFast z) ∧
        (∀ i : Family,
          ContDiff ℝ (max m 16+1 : ℕ) (T i) ∧ ContDiff ℝ (max m 16+1 : ℕ) (X i) ∧
          (∀ z, -(ε^50)/2 ≤ T i z - τ i ∧ T i z - τ i ≤ ε^50) ∧
          (∀ z, Tendsto (fun s => Pressure.row (ε*gauge i 1)
            (fderiv ℝ v.sol (event s (X i z) z) db)) (𝓝[<] (T i z)) atTop) ∧
          (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
            ‖iteratedFDeriv ℝ j (fun y => T i y - τ i) z‖ ≤ ε^16 ∧
            ‖iteratedFDeriv ℝ j (fun y => X i y - x i) z‖ ≤ ε^16) ∧
          normTen (fun z => T i z - τ i) + normTen (fun z => X i z - x i) ≤ 22*ε^16 ∧
          normTen (fun z => T i z - τ i) + normTen (fun z => X i z - x i) ≤ ε^2 ∧
          normTen (fun z => T i z - (i.τ/ε + (Linearized.timingData i).σ)) +
            normTen (fun z => X i z - (i.c*T i z + (Linearized.timingData i).ξ))
            ≤ 22*(2*d.C+3)*ε) ∧
        -- (iii) The first complete slab and the exact set missing at its end.
        0 < t ∧ (∀ i z, t ≤ T i z) ∧ (∃ z, t = T .rightFast z) ∧
        l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        (∀ z, 0 ≤ Cartesian.time 2 z → Cartesian.time 2 z ≤ t → z ∉ contacts T X →
          z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background 1) (ρ/2) ∧
            (0 < Cartesian.time 2 z → ContDiffAt ℝ 5 v.sol z)) ∧
        IsGreatest {h : ℝ | 0 ≤ h ∧ ∀ q, 0 ≤ Cartesian.time 2 q →
          Cartesian.time 2 q < h → q ∈ v.dom} t ∧
        (∀ s z, event t s z ∉ v.dom ↔ t = T .rightFast z ∧ s = X .rightFast z) ∧
        -- The incoming chart, trace, gradient and rank-one limit at each point.
        ∀ i, ∃ b c e, IncomingSurface (max m 16) v i b c e 1 ε (τ i-ε^50) (T i) (X i) ∧
          Comparison.PhysicalChart (max m 16) v i e A 1 ε (τ i-ε^50) (T i) (X i) ∧
          ∀ z, ∃ (B : ℝ) (u : PressureRows.Args) (xc : ℝ → ℝ),
            let L := residue e (gauge i 1) u (angularGradient (T i) z)
            BranchFamily e (gauge i 1) i u ∧
            TraceEstimate v A ε (τ i-ε^50) (T i z) (X i z) z B u.1 (ε • e.vector u) ∧
            GradientEstimate v i A 1 ε (τ i-ε^50) (T i z) (X i z) z xc ∧
            SharpTrace (physicalTrace v (T i z) z) (X i z)
              ((B^((1:ℝ)/3))⁻¹ • ε • e.vector u) ∧
            1/2 < numerator e u (angularGradient (T i) z) ∧
              numerator e u (angularGradient (T i) z) < 3/2 ∧ derivative e (gauge i 1) u ≠ 0 ∧
            angularGradient (X i) z = u.2 + e.speed u • angularGradient (T i) z ∧
            Set.range L = Set.range (fun r : ℝ => r • physicalColumn e (gauge i 1) u) ∧
            (IsLocalMin (T i) z → angularGradient (X i) z = u.2 ∧
              Tendsto (fun s => (T i z-s) * fderiv ℝ v.sol (event s (xc s) z) db p)
                (𝓝[<] (T i z)) (𝓝 (-(gamma*u.1 p)/(length u.2 * derivative e (gauge i 1) u)))) ∧
            L db p ≠ 0 ∧ (∀ h, L h = covector e u h • L db) ∧
            Tendsto (fun s => (T i z-s) • fderiv ℝ v.sol (event s (xc s) z))
              (𝓝[<] (T i z)) (𝓝 L) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,applyN⟩ := charts_example m
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,applyρ⟩ := applyN N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,applyε⟩ := applyρ ρ hρ
  refine ⟨A,hA,ε₀,hε₀,?_⟩
  intro ε hε
  obtain ⟨τ,a,x,l,G,H₀,U,plane,b,c,e,_,_,solve⟩ := applyε ε hε
  refine ⟨τ,a,x,l,G,H₀,U,plane,?_⟩
  intro Z hZ ξ
  obtain ⟨_,_,_,_,_,v,start,T,X,R,t,roof,sl,early,late,disj,order,first,reg,hits⟩ :=
    solve Z (by simpa only [Metric.mem_ball,dist_zero_right] using hZ)
  have earlier (i j : Family) (h : j.index < i.index) :
      (⨆ z, T i z) < (⨅ z, T j z) := by
    obtain ⟨y,z,hi,lt,hj⟩ := order i j h
    have high : IsGreatest (range (T i)) (T i y) :=
      ⟨⟨y,rfl⟩,by rintro _ ⟨w,rfl⟩; exact hi w⟩
    have low : IsLeast (range (T j)) (T j z) :=
      ⟨⟨z,rfl⟩,by rintro _ ⟨w,rfl⟩; exact hj w⟩
    change sSup (range (T i)) < sInf (range (T j))
    rwa [high.csSup_eq,low.csInf_eq]
  obtain ⟨attained,_,missing⟩ := sl.only_seven first
  refine ⟨v,roof.greatest,roof.physical,start,T,X,R,t,plane.spacelike R roof.top,
    roof.below,roof.edge,roof.missing,roof.regular,roof.separation,disj,reg,earlier _ _ (by decide),
    earlier _ _ (by decide),earlier _ _ (by decide),?_,sl.positive,sl.minimum.1,
    attained,early,late,sl.regular,sl.slab,missing,?_⟩
  · intro i
    have expansion := (roof.expansion i).2
    rw [Linearized.timingData_c] at expansion
    have inc := (hits i).1
    have loc := roof.location i
    have window := inc.2.2.2.2.1
    refine ⟨inc.smooth.1,inc.smooth.2,?_,fun z => (roof.pole i z).2.2.1,
      loc.price,sum_ten loc.price,loc.total,expansion⟩
    intro z
    obtain ⟨lo,hi⟩ := window z
    constructor <;> linarith only [lo,hi]
  intro i
  refine ⟨b i,c i,e i,(hits i).1,(hits i).2,?_⟩
  intro z
  obtain ⟨B,u,F,xc,tr,grad,dir,_,hu,_,fam,lo,hi,ne,angle,lim,pressure⟩ := (hits i).2.limits z
  obtain ⟨_,nz,line,span⟩ := residue_rank hu fam lo ne
  rw [dir] at tr
  exact ⟨B,u,xc,fam,tr,grad,tr.sharp hA hε.1,lo,hi,ne,angle,span,pressure,nz,line,lim⟩

#print axioms fixed_profile
/- The following two checks use the coefficients of the paper, without
naming any intermediate clocks, convergence assumptions or cutoffs. -/

private def timeCorrection (b : ℝ) (φ : ℝ → State) (a : Family → ℝ) (i : Family) :=
  arrival b φ i * B b φ i (a i) + (arrival b φ i)^2 * Q b φ i (a i)

private def displacement (b : ℝ) (φ : ℝ → State) (a : Family → ℝ) (i : Family) :=
  a i + arrival b φ i * (genuine i (background b) * projection b φ i (a i))

private def conclusions (m N P : ℕ) (b ρ ε A C : ℝ) (φ : ℝ → State) (a : Family → ℝ)
    (prior : Family → Family → Prop) : Prop :=
  ∃ (τ x : Family → ℝ) (l : ℝ),
    -- The reference is an actual unperturbed solution, chosen before the ball.
    (∃ v₀ : Development (Cauchy.problem (Metric.ball (background b) ρ)
          (cauchyDatum b φ ε 0)), ∃ G, PlaneDomain v₀ G τ x l) ∧
    (∀ i, l ≤ τ i) ∧ (∃ i, l = τ i) ∧
    (∀ i, |τ i - (arrival b φ i / ε + timeCorrection b φ a i)| ≤ C*ε ∧
      |x i - (c b i * τ i + displacement b φ a i)| ≤ 2*C*ε) ∧
  ∀ Z : H N, ‖Z‖ < ε^P →
    let ξ := representative (embed N Z)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∃ v : Development (Cauchy.problem (Metric.ball (background b) ρ)
        (cauchyDatum b φ ε ξ)),
      Greatest v ∧ Slab.Physical v ∧
      (∀ s z, v.sol (event 0 s z) = background b + ε • φ s + ξ (Cartesian.joinSpace 2 (s,z))) ∧
    ∃ (T X : SurfaceData) (R : Height) (t : ℝ),
      (∀ z, ∀ u ∈ Metric.ball (background b) ρ, ∀ w : State,
        1/128 * ‖w‖^2 ≤ metric u w w -
          ∑ j : Fin 3, fderiv ℝ (top R) z (Divergence.dx j) * metric u (symbol j u w) w) ∧
      under R ⊆ v.dom ∧ face R ∩ frontier v.dom = contacts T X ∧
      face R \ v.dom = contacts T X ∧
      (∀ z ∈ under R ∪ (face R \ contacts T X),
        z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background b) (ρ/2) ∧
          (0 < Cartesian.time 2 z → ContDiffAt ℝ 11 v.sol z)) ∧
      (∀ i j : Family, i.index < j.index → ∀ y z, 2*|T i y - T j z| < X j z - X i y) ∧
      Pairwise (fun i j => Disjoint (surface T X i) (surface T X j)) ∧
      ContDiff ℝ (max m 16+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
      (∀ i j, prior i j → (⨆ z, T i z) < (⨅ z, T j z)) ∧
      (∀ i : Family,
        ContDiff ℝ (max m 16+1 : ℕ) (T i) ∧ ContDiff ℝ (max m 16+1 : ℕ) (X i) ∧
        (∀ z, -(ε^50)/2 ≤ T i z - τ i ∧ T i z - τ i ≤ ε^50) ∧
        (∀ z, Tendsto (fun s => Pressure.row (ε*gauge i b)
          (fderiv ℝ v.sol (event s (X i z) z) db)) (𝓝[<] (T i z)) atTop) ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j (fun y => T i y - τ i) z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun y => X i y - x i) z‖ ≤ ε^16) ∧
        normTen (fun z => T i z - τ i) + normTen (fun z => X i z - x i) ≤ 22*ε^16 ∧
        normTen (fun z => T i z - τ i) + normTen (fun z => X i z - x i) ≤ ε^2 ∧
        normTen (fun z => T i z - (arrival b φ i / ε + timeCorrection b φ a i)) +
          normTen (fun z => X i z - (c b i * T i z + displacement b φ a i))
          ≤ 22*(2*C+3)*ε) ∧
      0 < t ∧ (∀ i z, t ≤ T i z) ∧ (∃ i z, t = T i z) ∧
      l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
      (∀ z, 0 ≤ Cartesian.time 2 z → Cartesian.time 2 z ≤ t → z ∉ contacts T X →
        z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background b) (ρ/2) ∧
          (0 < Cartesian.time 2 z → ContDiffAt ℝ 5 v.sol z)) ∧
      IsGreatest {h : ℝ | 0 ≤ h ∧ ∀ q, 0 ≤ Cartesian.time 2 q →
        Cartesian.time 2 q < h → q ∈ v.dom} t ∧
      (∀ s z, event t s z ∉ v.dom ↔ ∃ i, t = T i z ∧ s = X i z) ∧
      (∀ i z, t = T i z → ∀ j, ¬ prior j i) ∧
      ∀ i, ∃ B E e, IncomingSurface (max m 16) v i B E e b ε (τ i-ε^50) (T i) (X i) ∧
        Comparison.PhysicalChart (max m 16) v i e A b ε (τ i-ε^50) (T i) (X i) ∧
        Comparison.PhysicalLimits v i e A b ε (τ i-ε^50) (T i) (X i)

private theorem read_ball {m N P : ℕ} {b ρ ε A l : ℝ}
    {φ : ℝ → State} {a τ y x : Family → ℝ} {d : PlaneBounds} {G R : ℝ → ℝ}
    {U : PlaneRays.Profile} {prior : Family → Family → Prop}
    (hb : b ∈ fields) (h : InitialTest (background b) φ a (arrival b φ))
    (plane : PlaneResult b φ ε ρ d (timingData hb h) τ y x l R G U)
    (ball : Comparison.ChartBall A (max m 16) d (timingData hb h) τ x l N P b ε ρ φ prior) :
    conclusions m N P b ρ ε A d.C φ a prior := by
  obtain ⟨v₀,_,_,dom,_⟩ := plane.realize _ Metric.isOpen_ball
    plane.neighborhood.pressure (Set.Subset.refl _)
  obtain ⟨B,E,e,_,_,solve⟩ := ball
  refine ⟨τ,x,l,⟨v₀,G,dom⟩,plane.envelope.minimum.1,plane.envelope.minimum.2,
    fun i => ⟨(plane.expansion i).1,(plane.expansion i).2.1⟩,?_⟩
  intro Z hZ ξ
  obtain ⟨sm,per,div,_,_,v,start,T,X,R₁,t,roof,sl,early,late,disj,order,first,reg,hits⟩ :=
    solve Z (by simpa only [Metric.mem_ball,dist_zero_right] using hZ)
  refine ⟨sm,per,div,v,roof.greatest,roof.physical,start,T,X,R₁,t,
    plane.spacelike R₁ roof.top,roof.below,roof.edge,roof.missing,roof.regular,roof.separation,
    disj,reg,?_,?_,sl.positive,sl.minimum.1,sl.minimum.2,early,late,sl.regular,
    sl.slab,fun s z => (sl.missing s z).1,first,
    fun i => ⟨B i,E i,e i,(hits i).1,(hits i).2,(hits i).2.limits⟩⟩
  · intro i j hij
    obtain ⟨w,z,hi,lt,hj⟩ := order i j hij
    have high : IsGreatest (range (T i)) (T i w) :=
      ⟨⟨w,rfl⟩,by rintro _ ⟨u,rfl⟩; exact hi u⟩
    have low : IsLeast (range (T j)) (T j z) :=
      ⟨⟨z,rfl⟩,by rintro _ ⟨u,rfl⟩; exact hj u⟩
    change sSup (range (T i)) < sInf (range (T j))
    rwa [high.csSup_eq,low.csInf_eq]
  intro i
  have inc := (hits i).1
  have loc := roof.location i
  have window := inc.2.2.2.2.1
  refine ⟨inc.smooth.1,inc.smooth.2,?_,fun z => (roof.pole i z).2.2.1,
    loc.price,sum_ten loc.price,loc.total,(roof.expansion i).2⟩
  intro z
  obtain ⟨lo,hi⟩ := window z
  constructor <;> linarith only [lo,hi]

private theorem general_profile (m : ℕ) {b : ℝ} {φ : ℝ → State} {a : Family → ℝ}
    (hb : 0 < b ∧ 1 ≤ b^2 ∧ b^2 ≤ 21/20) (hφ : PlaneProfile φ)
    (hk : ∀ i, 0 < rate b φ i)
    (hm : ∀ i x, x ≠ a i →
      compression (background b) φ i (a i) < compression (background b) φ i x)
    (hcurv : ∀ i, 0 < deriv (deriv (compression (background b) φ i)) (a i))
    (hgap : ∀ i j, i ≠ j →
      2*|arrival b φ i-arrival b φ j| < |c b i*arrival b φ i-c b j*arrival b φ j|) :
    ∃ C > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
          conclusions m N P b ρ ε A C φ a (fun i j =>
            rate b φ j < rate b φ i ∨
            (rate b φ i = rate b φ j ∧ timeCorrection b φ a i < timeCorrection b φ a j)) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,applyN⟩ := charts_from_minima m hb hφ hk hm hcurv hgap
  refine ⟨d.C,d.positive.2.2.2.2.2.2,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,applyρ⟩ := applyN N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,applyε⟩ := applyρ ρ hρ
  refine ⟨A,hA,ε₀,hε₀,?_⟩
  intro ε hε
  obtain ⟨_,_,_,_,_,_,_,plane,ball⟩ := applyε ε hε
  exact read_ball (mem_fields.mpr hb) (test (mem_fields.mpr hb) hφ hk hm hcurv hgap) plane ball

private theorem compact_profiles (m : ℕ) {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {b : I → ℝ} {φ : I → ℝ → State} {a : I → Family → ℝ} {D : ℝ}
    (hb : ∀ s, 0 < b s ∧ 1 ≤ (b s)^2 ∧ (b s)^2 ≤ 21/20) (hc : Continuous b)
    (hφ : ∀ s, PlaneProfile (φ s)) (hf : ∀ n, Continuous (jet hφ n))
    (hs : ∀ s y, D < |y| → φ s y = 0) (hk : ∀ s i, 0 < rate (b s) (φ s) i)
    (hm : ∀ s i x, x ≠ a s i →
      compression (background (b s)) (φ s) i (a s i) < compression (background (b s)) (φ s) i x)
    (hcurv : ∀ s i, 0 < deriv (deriv (compression (background (b s)) (φ s) i)) (a s i))
    (hgap : ∀ s i j, i ≠ j →
      2*|arrival (b s) (φ s) i-arrival (b s) (φ s) j| <
        |c (b s) i*arrival (b s) (φ s) i-c (b s) j*arrival (b s) (φ s) j|) :
    ∃ C > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s,
          conclusions m N P (b s) ρ ε A C (φ s) (a s) (fun i j =>
            rate (b s) (φ s) j + δ ≤ rate (b s) (φ s) i ∨
            (rate (b s) (φ s) i = rate (b s) (φ s) j ∧
              timeCorrection (b s) (φ s) (a s) i + δ ≤ timeCorrection (b s) (φ s) (a s) j)) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,applyN⟩ := charts_uniform m hb hc hφ hf hs hk hm hcurv hgap
  refine ⟨d.C,d.positive.2.2.2.2.2.2,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,applyρ⟩ := applyN N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,applyδ⟩ := applyρ ρ hρ
  refine ⟨A,hA,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,applyε⟩ := applyδ δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε s
  obtain ⟨_,_,_,_,_,_,_,plane,ball⟩ := applyε ε hε s
  have field := mem_fields.mpr (hb s)
  have sim := test field (hφ s) (hk s) (hm s) (hcurv s) (hgap s)
  have eq : (fun i j => EarlierBy (timingData field sim i) (timingData field sim j) δ) =
      (fun i j => rate (b s) (φ s) j + δ ≤ rate (b s) (φ s) i ∨
        (rate (b s) (φ s) i = rate (b s) (φ s) j ∧
          timeCorrection (b s) (φ s) (a s) i + δ ≤ timeCorrection (b s) (φ s) (a s) j)) := by
    funext i j
    unfold EarlierBy
    rw [timingData_k,timingData_k]
    rfl
  rw [← eq]
  exact read_ball field sim plane ball

#print axioms general_profile
#print axioms compact_profiles
end MHDFourCusp.MHD.General.StatementAudit
end
