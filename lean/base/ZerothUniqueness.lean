import ClassicalSlab
import ZerothCurrent
import ZerothCone
import ZerothValue

/-!
# Uniqueness in physical coordinates

The larger cell is chosen using the speed on the compact state set.
The gradient bounds are then needed only in this finite cell. The
integral of the weighted difference vanishes on the initial slice.
Keeping the cutoff fixed while taking the lower time limit gives
zero difference throughout the central part of the final cell.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm Chain Weights MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E}

set_option maxHeartbeats 5200000 in
theorem slab_unique (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    {s b : ℝ} {U V : Space n → E} (u : ClassicalSlab period A D H s b U)
    (v : ClassicalSlab period A D H s b V) (initial : ∀ x, time n x = s → U x = V x) :
    ∀ x, time n x ∈ Icc s b → U x = V x := by
  intro x hx
  rcases hx.1.eq_or_lt with h | ht
  · exact initial x h.symm
  have sb := ht.le.trans hx.2
  have pu (i) : Function.Periodic U ((axes hr period hp).period i) := by
    rw [axes_period]; exact u.per i
  have pv (i) : Function.Periodic V ((axes hr period hp).period i) := by
    rw [axes_period]; exact v.per i
  obtain ⟨dir,C,F,normal,law,S,hW⟩ := slab_system hr period hp sys compact safe
  obtain ⟨ν,hν,speed⟩ := S.speed_exists 0
  let a := |longitudinal n x| + 1 + ν*(b-s)
  have width : |longitudinal n x| + 1 ≤ a :=
    le_add_of_nonneg_right (mul_nonneg hν.le (sub_nonneg.mpr sb))
  have ha : 0 < a := lt_of_lt_of_le (by positivity) width
  have widths (i) : lower a i < upper a period i := by
    cases i using Fin.cases with
    | zero => exact neg_lt_self ha
    | succ i => exact hp i
  let d : Reg.Cone (lower a) (upper a period) e none dir (Axes.origin e none)
      (spatial n) 0 s b := {
    cell := ⟨widths,normal,fun τ => by
      simpa only [Axes.origin,one_smul] using (hasDerivAt_id' τ).smul_const (e (n := n) none)⟩
    π := longitudinal n
    ρ := time n
    space := by intro τ z; simp [longitudinal,Axes.origin,e]
    clock := by intro τ z; simp [time,Axes.origin,e]
    pt := by simp [longitudinal,e]
    rt := by simp [time,e]
    ν := ν
    nonneg := hν.le
    times := sb
    wide := by
      change -a + ν*(b-s) < a - ν*(b-s)
      unfold a
      linarith only [abs_nonneg (longitudinal n x)] }
  let X := fun t z => Axes.origin e none t + spatial n z
  have clock (t z) : time n (X t z) = t := d.clock t z
  obtain ⟨L,hL,bu⟩ := u.bounded a ha
  obtain ⟨M,_,bv⟩ := v.bounded a ha
  obtain ⟨G,hG,current⟩ := zeroth_current S (max L M) (hL.trans (le_max_left _ _))
  let Y := fun y => B (U y) (U y - V y) (U y - V y)
  let P := fun j y => F j (U y) (U y - V y) (U y - V y)
  have eqn {W : Space n → E} {y : Space n} (h : equation A D W y) :
      directional e none W y + ∑ j, C j (W y) (directional e (dir j) W y) = 0 := by
    rw [law (W y) (fun i => directional e i W y),← add_assoc]
    exact h
  have here (t) (h : t ∈ Icc s b) (z) : U (X t z) ∈ S.W := by
    rw [hW]; exact u.states _ (by rwa [clock])
  have lowerBound (t) (h : t ∈ Icc s b) (z) :
      S.lower * ‖U (X t z) - V (X t z)‖^2 ≤ Y (X t z) :=
    (S.metric _ (here t h z) _).1
  have regular (t) (h : t ∈ Ioc s (time n x)) (z) (hz : z ∈ Icc (d.left t) (d.right t)) :
      ContDiffAt ℝ 1 Y (X t z) ∧ (∀ j, ContDiffAt ℝ 1 (P j) (X t z)) ∧
      |P 0 (X t z)| ≤ d.ν * Y (X t z) ∧
      directional e none Y (X t z) + (∑ j, directional e (dir j) (P j) (X t z)) ≤
        G * Y (X t z) := by
    have h' : t ∈ Ioc s b := ⟨h.1,h.2.trans hx.2⟩
    have h'' : time n (X t z) ∈ Ioc s b := by rwa [clock]
    have cell : z ∈ Icc (lower a) (upper a period) :=
      ⟨(d.outer h.1.le).1.trans hz.1,hz.2.trans (d.outer h.1.le).2⟩
    obtain ⟨hu,eu⟩ := u.pde _ h''
    obtain ⟨hv,ev⟩ := v.pde _ h''
    have first := here t (Ioc_subset_Icc_self h') z
    have second : V (X t z) ∈ S.W := by rw [hW]; exact v.states _ (Ioc_subset_Icc_self h'')
    have gu (j) : ‖directional e (dir j) U (X t z)‖ ≤ max L M := by
      rw [directional,← normal j,spatial_single]
      exact (bu t h' z cell j).trans (le_max_left _ _)
    have gv (j) : ‖directional e (dir j) V (X t z)‖ ≤ max L M := by
      rw [directional,← normal j,spatial_single]
      exact (bv t h' z cell j).trans (le_max_right _ _)
    obtain ⟨smooth,flux,ineq⟩ := current U V _ hu hv first second (eqn eu) (eqn ev) gu gv
    exact ⟨smooth,flux,speed _ first _,ineq⟩
  have pos (t) (h : t ∈ Ioc s (time n x)) (z) (_ : z ∈ Icc (d.left t) (d.right t)) :
      0 ≤ Y (X t z) :=
    (mul_nonneg S.pos.le (sq_nonneg _)).trans (lowerBound t ⟨h.1.le,h.2.trans hx.2⟩ z)
  have same (i) (hi : i ≠ (axes hr period hp).k) :
      upper a period i - lower a i = upper R period i - lower R i := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl
  have pair := Reg.transverse_of_period (axes hr period hp) (lower a) (upper a period)
    s b same pu pv
  let Z := Reg.liftCell (lower a) (upper a period) (Axes.origin e none) (spatial n)
  have faces (t) (h : t ∈ Ioc s (time n x)) (j) (hj : j ≠ 0) (z w)
      (hw : cellPair (lower a) (upper a period) j z w) :
      P j (Z t z) = P j (Z t w) := by
    obtain ⟨p,q⟩ := pair t ⟨h.1.le,h.2.trans hx.2⟩ j hj z w hw
    have eu : U (Z t w) = U (Z t z) := by
      simpa only [add_sub_cancel] using (show U (Z t z + (Z t w - Z t z)) = _ from p (Z t z))
    have ev : V (Z t w) = V (Z t z) := by
      simpa only [add_sub_cancel] using (show V (Z t z + (Z t w - Z t z)) = _ from q (Z t z))
    simp only [P,eu,ev]
  have cont : ContinuousOn (fun p : ℝ × Icc (lower a) (upper a period) => Y (Z p.1 p.2))
      (Icc s (time n x) ×ˢ univ) := by
    have maps : MapsTo (Function.uncurry Z) (Icc s (time n x) ×ˢ univ)
        {y | time n y ∈ Icc s b} := by
      intro p hp'
      change time n (X p.1 p.2.val) ∈ Icc s b
      rw [clock]; exact ⟨hp'.1.1,hp'.1.2.trans hx.2⟩
    have Ycont : ContinuousOn Y {y | time n y ∈ Icc s b} := by
      have Bcont : ContinuousOn (B ∘ U) {y | time n y ∈ Icc s b} :=
        (show ContinuousOn B H from fun z hz =>
          (sys.metric z (safe hz)).continuousAt.continuousWithinAt).comp u.cont u.states
      exact (Bcont.clm_apply (u.cont.sub v.cont)).clm_apply (u.cont.sub v.cont)
    exact Ycont.comp d.cell.chart.continuousOn maps
  have finalTime : time n x ∈ Ioc s b := ⟨ht,hx.2⟩
  have estimate := d.continuous_growth (Y := Y) (P := P) finalTime hG regular pos faces cont 1
  have zero (z : Icc (lower a) (upper a period)) :
      (d.cut 1 * Y) (Z s z) = 0 := by
    have h : U (Z s z) = V (Z s z) := initial _ (clock s z.val)
    simp only [Pi.mul_apply,Y,h,sub_self,map_zero,ContinuousLinearMap.zero_apply,mul_zero]
  have bound : (∫ z, (d.cut 1 * Y) (Z (time n x) z)
      ∂Cell.cellVolume (lower a) (upper a period)) ≤ 0 := by
    refine estimate.trans_eq ?_
    change Real.exp _ * (∫ z, (d.cut 1 * Y) (Z s z) ∂Cell.cellVolume (lower a) (upper a period)) = 0
    simp only [zero,integral_zero,mul_zero]
  obtain ⟨z,hz,transverse,eu,ev⟩ := spatial_pair hr hp pu pv x
  have inCell : z ∈ Icc (lower a) (upper a period) := by
    have hz' : |z 0| ≤ a := hz ▸ (le_trans (lt_add_one _).le width)
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact (abs_le.mp hz').1
      | succ j => exact (transverse j).1
    · intro i
      cases i using Fin.cases with
      | zero => exact (abs_le.mp hz').2
      | succ j => exact (transverse j).2
  have step := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 s) hν.le
  have left : d.left (time n x) 0 + 1 ≤ z 0 := by
    change -a + ν*(time n x-s)+1 ≤ z 0
    unfold a
    linarith only [step,hz,neg_le_abs (longitudinal n x)]
  have right : z 0 + 1 ≤ d.right (time n x) 0 := by
    change z 0 + 1 ≤ a - ν*(time n x-s)
    unfold a
    linarith only [step,hz,le_abs_self (longitudinal n x)]
  have last : time n x ∈ Ioc s (time n x) := ⟨ht,le_rfl⟩
  have vanishes := d.cut_zero (Y := Y) (h := time n x)
    (fun w hw => (regular _ last w hw).1.continuousAt) (pos _ last) bound z inCell left right
  rw [eu,ev]
  by_contra ne
  have nz : U (X (time n x) z) - V (X (time n x) z) ≠ 0 := sub_ne_zero.mpr ne
  exact not_le_of_gt (mul_pos S.pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)))
    ((lowerBound _ hx z).trans_eq vanishes)

end Cusp.Cartesian
