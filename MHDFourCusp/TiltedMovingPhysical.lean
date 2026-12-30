import MHDFourCusp.TiltedMovingGradient

/-!
# Physical cuspidal tube for a measured, tilted Cauchy chart

Every point of the indicated interval in Cartesian x is in the actual
Cauchy development. Both gradient constants are independent of the tilt,
the perturbation, the contact label and the time. The interval itself
has the cubic radius of the current pressure cell.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem)
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (Source Budget Trial atLabel normalLabel normalSpacing
  normalPosition physicalRay tubeLow tubeHigh tubeLow_pos tubeHigh_pos DomainTrace Differential)
open MHD.PressureRows (D db Chart)

/-- Cartesian graph point on a physical unit-speed fibre. -/
theorem normal_event {a b : Strip.Point 2} {q : PressureRows.Chart} {F : Point → Point}
    {s t x : ℝ} {y : Icc a b}
    (stamp : F (atLabel s (normalLabel y x)) = atLabel t (normalLabel y x)) :
    physicalRay q F (normalLabel y x) s =
      FullAtlas.event t (normalPosition q F y s x) (fun j => y.val j.succ) := by
  have lab : atLabel t (normalLabel y x) = FullAtlas.event t x (fun j => y.val j.succ) := by
    simpa using space_event t (normalLabel y x)
  rw [physicalRay,normalPosition,stamp,lab,event_graph]
  rfl

theorem slice_small (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ r T : ℝ,
      w.Δ*ε^2 ≤ r → T-0 ≤ (51/49)*ε^50 →
      ∀ s ∈ Ico 0 T, tubeHigh i w / tubeLow i k * (ε*(T-s)) ≤ (r/4)^2 := by
  let C := tubeHigh i w / tubeLow i k
  have hc := div_pos (tubeHigh_pos i w) (tubeLow_pos i hk)
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, C*(51/49)*ε^47 < (w.Δ/4)^2 :=
    (show ContinuousAt (fun x : ℝ => C*(51/49)*x^47) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using pow_pos (div_pos w.hΔ (by norm_num)) 2)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds] with ε he small
  intro r T width cap s hs
  have ht : T - s ≤ (51/49)*ε^50 := (sub_le_sub_left hs.1 _).trans cap
  have hΔ := w.hΔ
  have hε := he.1
  calc
    C * (ε*(T-s)) ≤ C * (ε*((51/49)*ε^50)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht he.1.le) hc.le
    _ ≤ (w.Δ*ε^2/4)^2 := by linarith only [mul_lt_mul_of_pos_right small (pow_pos he.1 4)]
    _ ≤ (r/4)^2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right width (by norm_num)) 2

/-- With the Cauchy entrance available, the remaining input is an open
trial on a centred subcell of that same entrance. -/
theorem pressure_tube_uniform (w : Budget) (i : Family) (ρ L M : ℝ) :
    let k := (timingData i).curvature/4
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {R δ κ K H₀ V G₀ Y Z₀ J Λ A₀ W X₀ : ℝ} {n q n₀ : ℕ}
      {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {ref : Reference ε 1 R U τ a x i},
      HighCell n q ρ δ L κ M K H₀ V G₀ Y Z₀ J Λ n₀ A₀ W X₀ B u ref →
      54 ≤ q → 3 ≤ n →
      ∀ {p b : Strip.Point 2} {g : Icc p b → ℝ} {r : ℝ}
        (d : Trial u (chart u ref ρ) B.start i ε g w),
        Icc p b ⊆ Icc B.lo B.hi → 0 < r → p 0 = -r → b 0 = r →
        ∃ G m X Z R₁ A v,
          LastSpacing i ε 0 d.T (fun s (y : Icc p b) => d.q.J (d.F (atLabel s y))) m G ∧
          DomainTrace u d.q d.F d.T G X Z R₁ A ∧ Continuous v ∧
          Differential u d.q d.F d.T G i ε (w.B₀+1) Z v ∧
          ∀ y, G y = 0 → (∀ z : Icc p b, (∀ j : Fin 2, z.val j.succ = y.val j.succ) → g z = 1) →
          ∃ f : ℝ → ℝ,
            let xc := fun s => normalPosition d.q d.F y s (f s)
            let pt := fun s x => FullAtlas.event (B.start+s) x (fun j => y.val j.succ)
            (∀ s ∈ Ico 0 d.T, Tube.Minimizes (normalSpacing d.q d.F y s) r (f s) ∧
              ∀ x, |x-xc s| < Tube.radius (tubeLow i k) r →
              let scale := ε*(d.T-s)+|x-xc s|^((2:ℝ)/3)
              pt s x ∈ u.dom ∧ l*ε / scale ≤ ‖D db u.sol (pt s x)‖ ∧
                ‖D db u.sol (pt s x)‖ ≤ H*ε / scale) ∧
            Tendsto f (𝓝[<] d.T) (𝓝 (y.val 0)) ∧
            Tendsto xc (𝓝[<] d.T) (𝓝 (X y)) ∧
            Tendsto (fun s => u.sol (pt s (xc s))) (𝓝[<] d.T) (𝓝 (Z y).1) ∧
            Tendsto (fun s => (d.T-s) • fderiv ℝ u.sol (pt s (xc s))) (𝓝[<] d.T)
              (𝓝 (Sobolev.poleMatrix d.q (Z y) (v y))) := by
  intro k
  have hk : 0 < k := div_pos (timingData i).curvature_pos (by norm_num)
  obtain ⟨C,hC,initial⟩ := initial_pressure_column i ρ L M
  obtain ⟨l,H,hl,hH,grad⟩ := w.gradient i hk hC
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i L ρ * ε < i.k/2 :=
    (show ContinuousAt (fun ε => Leading.shift i L ρ * ε) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  refine ⟨l,H,hl,hH,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,
    initial,grad,w.moving i hk,slice_small w i hk] with ε he room col measure center radius
  intro R δ κ K H₀ V G₀ Y Z₀ J Λ A₀ W X₀ n q n₀ B τ a x U ξ u ref cell hq hn
    p b g r d sub hr left right
  have src : Source u (chart u ref ρ) B.start ε (i.k/2) k A₀ B.lo B.hi := by
    have start := left_mem_Icc.mpr B.time
    refine Source.of_comparison Regional.planeProj Regional.planeProj_trans ref.Φ
      he.1 he.2.le hn room.le
      (fun y => (cell.points _ start y y.property).smooth)
      (fun y => (cell.points _ start y y.property).germ) cell.clock.entrance
      (fun y => cell.curvature _ start y y.property)
      (fun y => (cell.derivatives.regular _ start y y.property).position) ?_
    intro y
    obtain ⟨z,hz⟩ := cell.derivatives.comparison _ start y y.property
    exact ⟨z,hz.position⟩
  have here := src.restrict sub
  obtain ⟨G,m,X,Z,R₁,A,v,last,trace,cont,dif,move⟩ := center d hr left right here
  refine ⟨G,m,X,Z,R₁,A,v,last,trace,cont,dif,?_⟩
  intro y zero unit
  obtain ⟨f,lim,slices,_,_,pos,val,pole⟩ := move y zero unit
  refine ⟨f,?_⟩
  intro xc pt
  have estimate := measure d left right here rfl (fun z => col cell hq ⟨z,sub z.property⟩)
  have at_center (s) (hs : s ∈ Ico 0 d.T) :
      physicalRay d.q d.F (normalLabel y (f s)) s = pt s (xc s) :=
    normal_event ((slices s hs).2.2 _ (slices s hs).2.1.1).1
  refine ⟨?_,lim,pos,?_,?_⟩
  · intro s hs
    obtain ⟨tube,hmin,data⟩ := slices s hs
    refine ⟨hmin,?_⟩
    intro x hx scale
    have step := mul_pos he.1 (sub_pos.mpr hs.2)
    have small := radius r d.T (d.right.trans_eq right) last.duration s hs
    obtain ⟨z,hz,eq,_⟩ := tube.root step hmin small (fun z hz => (data z hz).2.2) hx
    have hz' := Ioo_subset_Icc_self hz
    have here' : physicalRay d.q d.F (normalLabel y z) s = pt s x := by
      rw [normal_event (data z hz').1,eq]
    have bound := estimate y s hs tube _ hmin z hz'
    dsimp only at bound
    rw [here',eq] at bound
    have pos' : 0 < scale := add_pos_of_pos_of_nonneg step (Real.rpow_nonneg (abs_nonneg _) _)
    refine ⟨bound.1,(div_le_iff₀ pos').mpr ?_,(le_div_iff₀ pos').mpr ?_⟩
    · rw [mul_comm _ scale]
      exact bound.2.1
    · rw [mul_comm _ scale]
      exact bound.2.2
  · apply val.congr'
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    rw [at_center s hs]
  · apply pole.congr'
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    rw [Fiber.jacobian,at_center s hs]
    change (B.start+d.T-Cartesian.time 2 (FullAtlas.event (B.start+s) _ _)) • _ = _
    rw [FullAtlas.time_event,add_sub_add_left_eq_sub]

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.pressure_tube_uniform

