import MHDFourCusp.TiltedRestart27Core
import MHDFourCusp.GeneralWallDisk
import MHDFourCusp.GeneralWallRoom

/-!
# Buffered physical sections with an independent sharp state bound
-/
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullBoundary
open Cartesian (time spaceProj)
open FullAtlas (Y)
open PressureRows (Chart D db label)
open PressureWord (Word jet Smooth state)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_event)
open PressureWord.Top (Cell cutMinimum cutLevel)
open PressureWord.Top.Joint.Collar (Interior foot)
open scoped ContDiff

private theorem flat_derivative_at {g : Divergence.Point → ℝ}
    (hg : ContDiff ℝ ∞ g) (hn : ∀ p (h : ℝ), g (p+h • db) = g p)
    (x : Divergence.Point) : D db g x = 0 := by
  let line := fun s : ℝ => x + s • db
  have h : HasDerivAt line db 0 := by
    simpa only [line,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const db).const_add x)
  have d := (hg.differentiable (by simp) (line 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have hi : g ∘ line = fun _ => g x := funext (hn x)
  rw [hi,show line 0 = x by simp [line]] at d
  exact d.unique (hasDerivAt_const _ _)

/-- The same index set, chart and clock will be used by the cut budget
and the pressure inverse. Both walls, and all six physical derivatives
on the cutoff transition, follow from the two disks at each angle. -/
theorem section_family_at (B A D₀ κ ρ C : ℝ) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hD : 0 ≤ D₀) (hκ : 0 < κ) (hρ : 0 < ρ) (hκρ : κ ≤ ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {U : State} {S₀ : Set State} {datum : Cauchy.Datum}
      (room : Centered.Room U S₀ ρ)
      (u : Development (Cauchy.problem S₀ datum)) (q Q : Chart)
      (b : PressureEnergy.Box) (t₀ c l r η m T : ℝ) (n : ℕ)
      (g : Divergence.Point → ℝ),
      0 < t₀ → 0 < T → T ≤ 2*ε^50 → η ≤ ρ → 6 ≤ n →
      b.lo 0 < b.hi 0 → (∀ i : Fin 2, b.lo i.succ = 0) →
      (∀ i : Fin 2, b.hi i.succ = 2*Real.pi) →
      (∀ p ∈ u.dom, q.u p = u.sol p) → ‖Q.e.ℓ‖ ≤ B / ε →
      ContDiff ℝ ∞ g → (∀ s z, g (event s z) = g (event 0 z)) →
      (∀ p (h : ℝ), g (p+h • db) = g p) →
      let f := fun x => g (event 0 x)
      ContDiff ℝ ∞ f → HeightPeriods f →
      (∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2) →
      (∀ z : Cell b, dist (q.args (event t₀ z)) (U,0) ≤ C*ε) →
      (∀ s ∈ Ico 0 T, m ≤ cutMinimum b (Q.J ∘ clockMap t₀ g) s) →
      (∀ s ∈ Ico 0 T, ∀ z : Cell b,
        let p := clockMap t₀ g (event s z)
        Smooth Q p ∧ Q.graph p ∈ u.dom ∧ Q.u =ᶠ[𝓝 (Q.graph p)] u.sol ∧
        Q.e.ℓ (Q.U p) = z.val 0+c ∧ Q.J p ≤ 1 ∧
        ‖state Q p - state q (event t₀ z)‖ ≤ ε^5) →
      (∀ y : Y 2, (∀ i, y i ∈ Icc 0 (2*Real.pi)) →
        ∀ v w, (v = b.lo 0 ∧ w = l) ∨ (v = b.hi 0 ∧ w = r) →
        |q.Φ (FullAtlas.event t₀ v y)-w| ≤ D₀*ε^26 ∧
        (∀ s ∈ Ico 0 T, |Q.Φ (clockMap t₀ g (event s (normalPoint v y))) -
          q.Φ (FullAtlas.event t₀ v y)| ≤ D₀*ε^41) ∧
        Interior u q.u t₀ (ε^8/4) (6*ε^50) ε A n (foot q t₀ (Fin.cases v y)) ∧
        ∀ p, t₀ ≤ time 2 p → time 2 p-t₀ ≤ 6*ε^50 →
          ‖spaceProj 2 p-foot q t₀ (Fin.cases v y)‖ ≤ ε^8/4 → q.u p ∈ Metric.ball U η) →
      let I := ↥(Ico (0:ℝ) T)
      let W := sideWidth ε
      let a := (r-l)/2+W/4
      0 < a+W/4 ∧
      ∃ (R S : I → Space → ℝ) (H : ℝ), 0 ≤ H ∧
        LocalCutShape R S ((l+r)/2) (a+W/4) (ε^50) ∧
        (∀ i x (β : List (Fin 3)), 0 < β.length → β.length ≤ 7 →
          ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) β (R i) x‖ ≤ H) ∧
        ∃ G : BufferedCoreSection (General.Slab.enlarge room.ambient u) b R l r W
        (ρ + dist U rest) (A/ε^48) m 1,
          (∀ i, G.q i = Q ∧ G.a i = t₀ ∧ G.g i = g ∧ G.s i = i.val) ∧
          (∀ i X (y : Y 2), X ∈ Icc (l-W) (r+W) →
            (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
            u.sol (graphEvent (R i) (normalPoint X y)) ∈ Metric.closedBall U ρ) ∧
          ∀ i : I, ∀ y : Y 2, (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
            let k := g (event 0 (normalPoint 0 y))
            SectionAt U Q u.sol (t₀+i.val*k) y (b.lo 0) (b.hi 0) c l r W κ ε ∧
            ∀ x ∈ Icc (l-ε^20) (r+ε^20), R i (normalPoint x y) = t₀+i.val*k ∧
              S i (normalPoint x y)-R i (normalPoint x y) = ε^50 := by
  have hsmall : 0 < min (κ/4) (ρ/2) := by positivity
  have small : ∀ᶠ ε : ℝ in 𝓝 0, C*ε < min (κ/4) (ρ/2) :=
    (show ContinuousAt (fun x : ℝ => C*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hsmall)
  have drift : ∀ᶠ ε : ℝ in 𝓝 0, ε^5 < min (κ/4) (ρ/2) :=
    (show ContinuousAt (fun x : ℝ => x^5) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hsmall)
  filter_upwards [disk_wall_at A D₀ κ B hB hA hD hκ,family_threshold,
    wall_threshold 0 κ 0 hκ,small.filter_mono nhdsWithin_le_nhds,
    drift.filter_mono nhdsWithin_le_nhds] with ε obtainDisk crop limits small' drift'
  intro U S₀ datum room u q Q b t₀ c l r η m T n g ht₀ hT cap hη hn hwidth hlo hhi agree row
    hg fixed normal f hf per slope start floor old ends I W a
  have he := limits.1
  have hW : 0 < W := by unfold W sideWidth; positivity
  have hW' : ε^20 ≤ W/4 := by
    unfold W sideWidth
    linarith only [limits.2.2.1]
  have times (i : I) : i.val ∈ Icc 0 (2*ε^50) := ⟨i.property.1,i.property.2.le.trans cap⟩
  have near (i : I) (z : Cell b) :=
    core_room_at drift'.le ((start z).trans small'.le)
      (old i.val i.property z).2.2.2.2.2
  have hold (i : I) (y : Y 2) (hy : ∀ j, y j ∈ Icc 0 (2*Real.pi)) :=
    obtainDisk U u q Q t₀ (t₀+i.val*f (normalPoint 0 y)) (b.lo 0) (b.hi 0) c l r η ρ y n
      ht₀ (by
        obtain ⟨hflo,hfhi⟩ := (slope (normalPoint 0 y)).1
        have up := mul_le_mul_of_nonneg_left hfhi (times i).1
        exact ⟨le_add_of_nonneg_right (mul_nonneg (times i).1 (by linarith only [hflo])),
          by linarith only [up,(times i).2,pow_pos he 50]⟩)
      hwidth hη hn agree row (by
        intro v hv p
        let z : Cell b := ⟨normalPoint v y,
          ⟨fun j => Fin.cases hv.1 (fun i => (hlo i).symm ▸ (hy i).1) j,
           fun j => Fin.cases hv.2 (fun i => (hhi i).symm ▸ (hy i).2) j⟩⟩
        have hp : clockMap t₀ g (event i.val z) = p := clock_ray fixed normal _ _ _ _
        rw [← hp]
        obtain ⟨sm,_,field,gauge,upper,_⟩ := old i.val i.property z
        exact ⟨sm.valid,field,gauge,upper,(near i z).2⟩)
      (by
        intro v w hw
        obtain ⟨base,move,rest⟩ := ends y hy v w hw
        have step := move i.val i.property
        rw [clock_ray fixed normal] at step
        exact ⟨base,step,rest⟩)
  have width := (hold ⟨0,le_rfl,hT⟩ 0
    (fun _ => ⟨le_rfl,mul_nonneg (by norm_num) Real.pi_pos.le⟩)).1.margin.width
  refine ⟨by unfold a; linarith only [width,hW,hW'],?_⟩
  obtain ⟨R,S,H,hH,shape,time,flat,words⟩ :=
    crop ((l+r)/2) a t₀ f ht₀ hf per slope (fun i : I => i.val) times
  have wide : Metric.closedBall U ρ ⊆ Metric.closedBall rest (ρ + dist U rest) :=
    fun _ hv => Metric.mem_closedBall.mpr
      ((dist_triangle _ U _).trans (add_le_add (Metric.mem_closedBall.mp hv) le_rfl))
  let G : BufferedCoreSection (General.Slab.enlarge room.ambient u) b R l r W
        (ρ + dist U rest) (A/ε^48) m 1 := {
    q := fun _ => Q
    a := fun _ => t₀
    s := fun i => i.val
    g := fun _ => g
    gSmooth := fun _ => hg
    gNormal := fun _ => normal
    gFlat := fun _ _ => flat_derivative_at hg normal _
    boxLo := hlo
    boxHi := hhi
    plateau := by
      intro i x hl hr
      rw [fixed]
      exact (flat i x (abs_le.mpr ⟨by unfold a; linarith only [hl,hW],
        by unfold a; linarith only [hr,hW]⟩)).1
    chart := fun i z => (old i.val i.property z).1
    spacing := by
      intro i z
      refine ⟨(floor _ i.property).trans ?_,(old _ i.property z).2.2.2.2.1⟩
      show cutMinimum b (Q.J ∘ clockMap t₀ g) i.val ≤
        cutLevel b (Q.J ∘ clockMap t₀ g) i.val z
      refine csInf_le ?_ (mem_range_self z)
      refine ⟨0,?_⟩
      rintro _ ⟨v,rfl⟩
      exact (old _ i.property v).1.valid.positive.le
    reaches := by
      intro i z p
      obtain ⟨_,inside,field,_⟩ := old i.val i.property z
      refine ⟨inside,?_,field⟩
      have eq : Q.u p = u.sol p := field.self_of_nhds
      apply wide
      change u.sol p ∈ Metric.closedBall U ρ
      rw [← eq]
      exact Metric.mem_closedBall.mpr (near i z).1
    left := by
      intro i y hy
      rw [clock_ray fixed normal]
      exact (hold i y hy).2.1
    right := by
      intro i y hy
      rw [clock_ray fixed normal]
      exact (hold i y hy).2.2.1
    collar := by
      intro i x y _ hy hx p
      have eq : p = FullAtlas.event (R i (normalPoint x y)) x y := event_normalPoint _ _ _
      rw [eq]
      have wall := (hold i y hy).2.2.2 _ (time i (normalPoint x y)) x hx
      exact ⟨wall.1,wide wall.2.1,wall.2.2⟩ }
  refine ⟨R,S,H,hH,shape,words,G,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i X y hX hy
    rw [show graphEvent (R i) (normalPoint X y) =
      FullAtlas.event (R i (normalPoint X y)) X y from event_normalPoint _ _ _]
    by_cases edge : |X-l| ≤ W ∨ |X-r| ≤ W
    · exact ((hold i y hy).2.2.2 _ (time i (normalPoint X y)) X edge).2.1
    have xl : l+W < X := by
      apply lt_of_not_ge
      intro wrong
      exact edge (.inl (abs_le.mpr ⟨by linarith only [hX.1],by linarith only [wrong]⟩))
    have xr : X < r-W := by
      apply lt_of_not_ge
      intro wrong
      exact edge (.inr (abs_le.mpr ⟨by linarith only [wrong],by linarith only [hX.2]⟩))
    have range : X ∈ Icc (l-ε^20) (r+ε^20) :=
      ⟨by linarith only [xl,hW,pow_pos he 20],by linarith only [xr,hW,pow_pos he 20]⟩
    have eq : f (normalPoint X y) = f (normalPoint 0 y) := by
      unfold f
      rw [section_event_normal_shift 0 X y,normal]
    have cut := (hold i y hy).1
    rw [(flat i (normalPoint X y) (cut.flat X range)).1,eq]
    exact Metric.mem_closedBall.mpr ((cut.spectral X range).2.1.trans hκρ)
  intro i y hy k
  have cut := (hold i y hy).1
  refine ⟨cut,?_⟩
  intro x hx
  have h := flat i (normalPoint x y) (cut.flat x hx)
  have eq : f (normalPoint x y) = k := by
    unfold f
    rw [section_event_normal_shift 0 x y,normal]
  rwa [eq] at h

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.section_family_at
