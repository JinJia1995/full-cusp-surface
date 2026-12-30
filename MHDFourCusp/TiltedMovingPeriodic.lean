import MHDFourCusp.TiltedMovingSupport
import FiberMinimum

/-!
# A quadratic upper support for the time graph, including both seams

Use the exact clock on the whole transverse plane, identify its
derivatives on the closed fundamental cell and then lift periodically.
At the contact label, the sum of the two opposite increments of the
last spacing is quadratic. Positivity of the opposite increment lets
us discard it, without assuming angular differentiability of the
limiting chart or of the selected label.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope qCos rate)
open FullAtlas (event liftY)
open PressureRows (Chart Axis dy)
open Divergence (dt)
open History (speed)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {w : Budget}
  {a b : Strip.Point 2} {t₀ ε κ : ℝ} {i : Family} {z : Angles} {p : Slope}

/-- An integer period lift for any prescribed longitudinal label. -/
theorem angle_label_at {l : ℝ} (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (hl : l ∈ Icc (a 0) (b 0)) (v : Angles) :
    ∃ y : Icc a b, y.val 0 = l ∧
      ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v y j := by
  choose n h using fun j : Fin 2 =>
    (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (v j) 0).exists
  let y : Strip.Point 2 := Fin.cases l (fun j => v j - n j • (2*Real.pi))
  have sub : y ∈ Icc a b := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact hl.1
      | succ j => simpa [y,lo] using (h j).1
    · intro j
      cases j using Fin.cases with
      | zero => exact hl.2
      | succ j => simpa [y,up] using (h j).2.le
  refine ⟨⟨y,sub⟩,rfl,fun j => ⟨-n j,?_⟩⟩
  simp [offset,y]

private theorem event_period {l s : ℝ} {v : Angles} {y : Icc a b}
    {f : Point → ℝ} (per : ∀ j : Axis, Function.Periodic f ((2*Real.pi) • dy j))
    (lab : y.val 0 = l) (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v y j) :
    ∃ d : Point, Function.Periodic f d ∧ atLabel s y = event s l v + d := by
  choose n hn using phase
  let turn := fun j : Fin 2 => n j • ((2*Real.pi) • dy j)
  refine ⟨turn 0 + turn 1,((per 0).zsmul _).add_period ((per 1).zsmul _),?_⟩
  funext j
  cases j with
  | none => simp [event,liftY,atLabel,turn,dt,dy,Divergence.dx,Cartesian.e]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [event,liftY,atLabel,lab,turn,dt,dy,Divergence.dx,Cartesian.e]
    | succ j =>
      have h : (turn 0 + turn 1) (some j.succ) = (n j : ℝ)*(2*Real.pi) := by
        fin_cases j <;> simp [turn,dy,Divergence.dx,Cartesian.e] <;> ring
      rw [Pi.add_apply,h,hn j]
      simp [event,liftY,atLabel,dt,Cartesian.e,offset,Pi.single_apply]

/-- The extension is used only for evaluating derivatives and taking
limits. On the given trial cell the equality is pointwise for every
clock reading, including a face point. -/
def torusClock (t₀ κ : ℝ) (z : Angles) (p : Slope) (x : Point) : Point :=
  x + (t₀+x none*torusProfile z κ p x) • dt

private theorem clock_smooth : ContDiff ℝ ∞ (torusClock t₀ κ z p) :=
  contDiff_id.add ((contDiff_const.add
    ((contDiff_apply ℝ ℝ none).mul (torusProfile_smooth z κ p))).smul contDiff_const)

private theorem clock_label (t₀ κ s : ℝ) (z : Angles) (p : Slope) (y : Icc a b) :
    torusClock t₀ κ z p (atLabel s y) = atLabel (t₀+s*speed κ p (offset z y)) y := by
  have he : 1+torusProfile z κ p (atLabel s y) = speed κ p (offset z y) := by
    simpa only [one_mul,one_smul] using torusProfile_rate z κ p 1 s y
  have ht : atLabel s y none = s := by simp [atLabel,dt,Cartesian.e]
  rw [torusClock,ht,← he]
  let A := torusProfile z κ p (atLabel s y)
  change s • dt + Cartesian.spatial 2 y + (t₀+s*A) • dt =
    (t₀+s*(1+A)) • dt + Cartesian.spatial 2 y
  rw [show t₀+s*(1+A) = s+(t₀+s*A) by ring,add_smul s (t₀+s*A) dt,add_right_comm]

private theorem Trial.torus_spacing_periodic (d : Trial u q₀ t₀ i ε
    (fun y : Icc a b => speed κ p (offset z y)) w)
    (per : ∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j)) (j : Axis) :
    Function.Periodic (d.q.J ∘ torusClock t₀ κ z p) ((2*Real.pi) • dy j) := by
  intro x
  have none : (x + (2*Real.pi) • dy j) Option.none = x Option.none := by
    simp [dy,Divergence.dx,Cartesian.e]
  simp only [Function.comp_apply,torusClock,none,torusProfile_periodic z κ p j x]
  rw [add_right_comm,spacing_periodic d.q (per j)]

private theorem Trial.torus_spacing_eq (d : Trial u q₀ t₀ i ε
    (fun y : Icc a b => speed κ p (offset z y)) w) (s) (y : Icc a b) :
    (d.q.J ∘ torusClock t₀ κ z p) (atLabel s y) = d.q.J (d.F (atLabel s y)) := by
  rw [Function.comp_apply,clock_label,d.clock]

private theorem Trial.torus_spacing_bound (d : Trial u q₀ t₀ i ε
    (fun y : Icc a b => speed κ p (offset z y)) w)
    (per : ∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    {s l C : ℝ} (hs : s ∈ Ico 0 d.T)
    (bound : ∀ y : Icc a b, ‖iteratedFDeriv ℝ 2 (d.q.J ∘ d.F) (atLabel s y)‖ ≤ C)
    (hl : l ∈ Icc (a 0) (b 0)) (v : Angles) :
    let f := d.q.J ∘ torusClock t₀ κ z p
    ContDiffAt ℝ ∞ f (event s l v) ∧ ‖iteratedFDeriv ℝ 2 f (event s l v)‖ ≤ C ∧
      0 < f (event s l v) := by
  intro f
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up hl v
  obtain ⟨e,period,move⟩ := event_period (s := s) (d.torus_spacing_periodic per) lab phase
  have sm := (d.data s hs y).1
  have reg : ContDiffAt ℝ ∞ f (atLabel s y) := by
    have h : ContDiffAt ℝ ∞ d.q.J (torusClock t₀ κ z p (atLabel s y)) := by
      rw [clock_label,← d.clock s y]
      exact step_smooth sm.graph normalIndex
    exact h.comp _ clock_smooth.contDiffAt
  let side : Index → Set ℝ := fun j => match j with
    | none => univ
    | some j => Icc (a j) (b j)
  let D := Set.pi univ side
  have diff : UniqueDiffOn ℝ D := by
    apply UniqueDiffOn.univ_pi
    intro j
    cases j with
    | none => exact uniqueDiffOn_univ
    | some j => exact uniqueDiffOn_Icc (d.sides j)
  have mem : atLabel s y ∈ D := by
    intro j _
    cases j with
    | none => exact mem_univ _
    | some j =>
      have eq : atLabel s y (some j) = y.val j := by simp [atLabel,dt,Cartesian.e]
      rw [eq]
      exact ⟨y.property.1 j,y.property.2 j⟩
  have same : EqOn f (d.q.J ∘ d.F) D := by
    intro x hx
    let l : Strip.Point 2 := fun j => x (some j)
    have ml : l ∈ Icc a b :=
      ⟨fun j => (show l j ∈ Icc _ _ from hx (some j) (mem_univ _)).1,
       fun j => (show l j ∈ Icc _ _ from hx (some j) (mem_univ _)).2⟩
    have eq : x = atLabel (x none) l := by
      funext j
      cases j <;> simp [atLabel,l,dt,Cartesian.e]
    rw [eq]
    exact d.torus_spacing_eq (x none) ⟨l,ml⟩
  have eq := iteratedFDerivWithin_congr (𝕜 := ℝ) same mem 2
  have order : (↑(2:ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (2:ℕ∞)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv diff (reg.of_le order) mem,
    iteratedFDerivWithin_eq_iteratedFDeriv diff ((d.spacing_smooth s hs y).of_le order) mem] at eq
  have b₀ := (congrArg norm eq).trans_le (bound y)
  have h₀ : 0 < f (atLabel s y) := sm.valid.positive.trans_eq (d.torus_spacing_eq _ _).symm
  rw [move] at reg b₀ h₀
  have hg : (fun x => f (x+e)) = f := funext period
  refine ⟨?_,?_,h₀.trans_eq (period (event s l v))⟩
  · have hc := reg.comp (f := fun x => x+e) (event s l v) (contDiffAt_id.add contDiffAt_const)
    change ContDiffAt ℝ ∞ (fun x => f (x+e)) _ at hc
    rwa [hg] at hc
  rw [← iteratedFDeriv_comp_add_right, hg] at b₀
  exact b₀

private theorem two_sides {f : Point → ℝ} {base v : Point} {C : ℝ}
    (reg : ∀ x ∈ Icc (-1:ℝ) 1, let y := base + x • v
      ContDiffAt ℝ ∞ f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧ 0 < f y) :
    f (base+v) ≤ 2*f base + C*‖v‖^2 := by
  let path := fun x : ℝ => base + x • v
  let g := fun x => fderiv ℝ f (path x) v
  let k := fun x => fderiv ℝ (fderiv ℝ f) (path x) v v
  have dpath (x) : HasDerivAt path v x := by
    simpa only [one_smul] using ((hasDerivAt_id' x).smul_const v).const_add base
  have jet (x) (hx : x ∈ Icc (-1:ℝ) 1) : HasDerivAt (f ∘ path) (g x) x ∧
      HasDerivAt g (k x) x ∧ -(C*‖v‖^2) ≤ k x ∧ k x ≤ C*‖v‖^2 := by
    have hs : ContDiffAt ℝ ∞ f (path x) := (reg x hx).1
    have bound : ‖iteratedFDeriv ℝ 2 f (path x)‖ ≤ C := (reg x hx).2.1
    have dd : ‖fderiv ℝ (fderiv ℝ f) (path x)‖ ≤ C := by
      change ‖iteratedFDeriv ℝ (1+1) f (path x)‖ ≤ C at bound
      rw [← norm_iteratedFDeriv_fderiv (n := 1),← norm_iteratedFDeriv_fderiv (n := 0),
        norm_iteratedFDeriv_zero] at bound
      exact bound
    have kk : |k x| ≤ C*‖v‖^2 := by
      let M := fderiv ℝ (fderiv ℝ f) (path x)
      rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
      exact ((M v).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((M.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right dd (norm_nonneg _))) (norm_nonneg _))
    refine ⟨(hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (dpath x),?_,abs_le.mp kk⟩
    have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x
      (hd.hasFDerivAt.comp_hasDerivAt x (dpath x))
  have s : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have m : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have t : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have low := (Cusp.SimpleWave.fiber_taylor s m jet).2
  have high := (Cusp.SimpleWave.fiber_taylor s t jet).2
  have pos := (reg (-1) m).2.2
  simp only [Function.comp_apply,path,zero_smul,one_smul,add_zero] at low high
  linarith only [low,high,pos]

private theorem event_line (s l : ℝ) (z v : Angles) (x : ℝ) :
    event s l (z + x • v) = event s l z + x • liftY v := by
  rw [event,event,add_assoc _ (liftY z) (x • liftY v)]
  congr 1
  funext j
  cases j with
  | none => simp [liftY]
  | some j => cases j using Fin.cases <;> simp [liftY]

private theorem lift_bound (v : Angles) : ‖liftY v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro j
  cases j with
  | none => simp [liftY]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [liftY]
    | succ j => exact norm_le_pi_norm v j

/-- A quadratic price at the *same* longitudinal contact label on
every neighboring angular fibre. No derivative of the minimizing
label enters this comparison. -/
theorem Budget.angle_gap (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart} {a b : Strip.Point 2}
        {p : Slope} {z : Angles} {t₀ κ : ℝ}
        (d : Trial u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)) w)
        {m : ℝ → ℝ} {G : Icc a b → ℝ},
        (∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j)) →
        (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        LastSpacing i ε 0 d.T (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y))) m G →
        ∀ y, G y = 0 → (∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j) →
        ∀ v : Angles, ∀ y' : Icc a b, y'.val 0 = y.val 0 →
          (∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v y' j) →
          G y' ≤ 256*(w.B₀+2) * ‖v-z‖^2 := by
  filter_upwards [w.iterated_bound i] with ε bound
  intro P u q₀ a b p z t₀ κ d m G per lo up last y zero phase v y' height phase'
  let C := 256*(w.B₀+2)
  let l := y.val 0
  let f := d.q.J ∘ torusClock t₀ κ z p
  have hl : l ∈ Icc (a 0) (b 0) := ⟨y.property.1 0,y.property.2 0⟩
  have eq (s : ℝ) (v : Angles) (j : Icc a b) (lab : j.val 0 = l)
      (ph : ∀ k, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v j k) :
      f (event s l v) = d.q.J (d.F (atLabel s j)) := by
    obtain ⟨e,h,move⟩ := event_period (s := s) (d.torus_spacing_periodic per) lab ph
    rw [← d.torus_spacing_eq s j,move,h (event s l v)]
  have step : ∀ᶠ s in 𝓝[<] d.T,
      d.q.J (d.F (atLabel s y')) ≤ 2*d.q.J (d.F (atLabel s y)) + C*‖v-z‖^2 := by
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    have reg (θ) := d.torus_spacing_bound per lo up hs (fun j => bound d s hs j 2 (by decide)) hl θ
    have price := two_sides (f := f) (C := C) (base := event s l z) (v := liftY (v-z))
      (fun x _ => by rw [← event_line]; exact reg _)
    have move : event s l z + liftY (v-z) = event s l v := by
      simpa using (event_line s l z (v-z) 1).symm
    rw [move,eq s v y' height phase',eq s z y rfl phase] at price
    have hn : 0 ≤ C := by have := w.hB; unfold C; positivity
    exact price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (lift_bound _) 2) hn))
  have h := le_of_tendsto_of_tendsto (last.limit.tendsto_at y')
    (((last.limit.tendsto_at y).const_mul 2).add_const (C*‖v-z‖^2)) step
  simpa only [zero,mul_zero,zero_add] using h

#print axioms Budget.angle_gap
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
