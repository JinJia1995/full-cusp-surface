import MHDFourCusp.RawBootstrap

/-!
# The strong wave and the state up to a first possible loss of a bound

Fix one label in its own strip. First integrate the equation for v, whose
right side has size O(ε^(p+1)). Use this improved estimate in the equation
for J. The coefficient of ε in the leading part of Jₜ must be bounded
independently of the bootstrap constant.

For the state we estimate the vector derivative itself. In a foreign
strip multiply it by the spacing. The resulting estimate controls the
variation in terms of the change of the oriented label. This comparison
also applies on a closed interval with a wall as either endpoint.
-/
set_option autoImplicit false

namespace MHDFourCusp.StrongEstimate
open Set Filter Topology Wall MHD WeakEstimate
open scoped ContDiff
noncomputable section

variable {K : Set State} {N p : ℕ} {B G H I L A δ ε b : ℝ}
variable {U : Profile} {i : Family} {P : Track}

def factor (i j : Family) (u : State) : State :=
  (eigenvalue i u - eigenvalue j u) • column j u

/-- G depends on the compact state set alone. -/
structure Coeff (K : Set State) (G : ℝ) : Prop where
  nonneg : 0 ≤ G
  speed : ∀ u ∈ K, ∀ i j, |PlaneEquations.speedDerivative i u j| ≤ G
  state : ∀ u ∈ K, ∀ i j, ‖factor i j u‖ ≤ G

theorem compact_coeff (hK : IsCompact K) (ho : K ⊆ oblique) :
    ∃ G, Coeff K G := by
  let f (a : Family × Family) (u : State) :=
    |PlaneEquations.speedDerivative a.1 u a.2| + ‖factor a.1 a.2 u‖
  have hc (a : Family × Family) : ContinuousOn (f a) K := by
    intro u hu
    have h := ho hu
    exact (((PlaneEquations.speedDerivative_smooth a.1 a.2 h).continuousAt.abs).add
      ((((eigenvalue_smooth a.1 h).continuousAt.sub
        (eigenvalue_smooth a.2 h).continuousAt).smul (column_smooth a.2 h).continuousAt).norm)
        ).continuousWithinAt
  choose c h using fun a => hK.exists_bound_of_continuousOn (hc a)
  let G := ∑ a, |c a|
  have hb (u) (hu : u ∈ K) (i j : Family) : f (i,j) u ≤ G := by
    have he := h (i,j) u hu
    rw [Real.norm_eq_abs] at he
    exact (le_abs_self _).trans (he.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (i,j)))))
  exact ⟨G,Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    fun u hu i j => (le_add_of_nonneg_right (norm_nonneg _)).trans (hb u hu i j),
    fun u hu i j => (le_add_of_nonneg_left (abs_nonneg _)).trans (hb u hu i j)⟩

def total (G : ℝ) : ℝ := Fintype.card Family * G

theorem Coeff.total_nonneg (c : Coeff K G) : 0 ≤ total G :=
  mul_nonneg (Nat.cast_nonneg _) c.nonneg

theorem sum_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Family → E} {w : Family → ℝ} {M : ℝ}
    (hr : ∀ j, ‖r j‖ ≤ G) (hw : ∀ j, |w j| ≤ M) :
    ‖∑ j, w j • r j‖ ≤ total G * M := by
  have hm := (abs_nonneg _).trans (hw .rightFast)
  calc
    _ ≤ ∑ _j : Family, M * G := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hw j) (hr j) (norm_nonneg _) hm
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,total]; ring

structure Size (p : ℕ) (I B H L ε : ℝ) : Prop where
  order : 2 ≤ p
  init : 0 ≤ I
  bootstrap : 0 ≤ B
  coeff : B ≤ H
  length : 0 ≤ L
  pos : 0 < ε
  small : ε ≤ 1

theorem Size.sq (s : Size p I B H L ε) : ε^p ≤ ε^2 :=
  pow_le_pow_of_le_one s.pos.le s.small s.order

theorem Size.one (s : Size p I B H L ε) : ε^p ≤ ε := by
  simpa using pow_le_pow_of_le_one s.pos.le s.small (le_trans (by decide : 1 ≤ 2) s.order)

theorem Size.product (s : Size p I B H L ε) {d : ℝ} (hd : d ≤ L/ε) :
    ε*d ≤ L := by
  rw [mul_comm]
  exact (le_div_iff₀ s.pos).mp hd

theorem Size.duration (s : Size p I B H L ε) {d : ℝ} (hd : d ≤ L/ε) (hp : 0 ≤ d) :
    ε^p*d ≤ L*ε := by
  calc
    _ ≤ ε^2*d := mul_le_mul_of_nonneg_right s.sq hp
    _ = ε*d*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (s.product hd) s.pos.le

/-- A fixed label on the principal characteristic. The trace at entry
has leading wave h, which in `ip:bootstrap` is the profile derivative.
Only regularity and the equations are needed at the terminal point. -/
structure Principal (i : Family) (U : Profile) (X : Point → ℝ) (a r t h b : ℝ)
    (K : Set State) (N p : ℕ) (I B L ε : ℝ) : Prop where
  order : r ≤ t
  length : t-r ≤ L/ε
  sol : ∀ y ∈ Icc r t, PlaneEquations.SolutionAt b U (Interaction.graph X (y,a))
  ray : ∀ y ∈ Icc r t, PlaneEquations.CharacteristicAt i U X (y,a)
  smoothU : ∀ y ∈ Icc r t, ContDiffAt ℝ ∞ U (Interaction.graph X (y,a))
  smoothX : ∀ y ∈ Icc r t, ContDiffAt ℝ ∞ X (y,a)
  initState : ‖PlaneEquations.pulled U X (r,a) - rest‖ ≤ I*ε
  initSpacing : |Interaction.spacing X (r,a) - 1| ≤ I*ε
  initWave : |PlaneEquations.amplitude i U X (r,a) - ε*h| ≤ I*ε^2
  profile : |h| ≤ I
  states : ∀ y ∈ Ico r t, PlaneEquations.pulled U X (y,a) ∈ K
  past : ∀ y ∈ Ico r t, RawStrip i U X (y,a) N p B ε

variable {X : Point → ℝ} {a r t h y : ℝ}

/-- A comparison up to the terminal time. No bound on the derivative
at that time occurs in this lemma. -/
theorem along_label {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} {D : ℝ}
    (hd : ∀ y ∈ Icc r t, DifferentiableAt ℝ F (y,a))
    (hb : ∀ y ∈ Ico r t, ‖fderiv ℝ F (y,a) (1,0)‖ ≤ D)
    (hy : y ∈ Icc r t) : ‖F (y,a) - F (r,a)‖ ≤ D * (y-r) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (f := fun z => F (z,a))
    (fun z hz => ((hd z hz).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z a))).hasDerivWithinAt)
    hb y hy

namespace Principal

variable (q : Principal i U X a r t h b K N p I B L ε) (s : Size p I B H L ε)
include q

def input (s : Size p I B H L ε) (hy : y ∈ Ico r t) : PureTime.Input K N B :=
  (q.past y hy).input s.pos.le s.small (le_trans (by decide) s.order)
    (q.sol y (Ico_subset_Icc_self hy)) (q.ray y (Ico_subset_Icc_self hy))
    (q.smoothU y (Ico_subset_Icc_self hy)) (q.smoothX y (Ico_subset_Icc_self hy))
    (q.states y hy)

theorem v_diff (hy : y ∈ Icc r t) :
    DifferentiableAt ℝ (PlaneEquations.amplitude i U X) (y,a) := by
  have hu := q.sol y hy
  exact (Interaction.spacing_differentiable (q.ray y hy).smooth).mul
    ((Interaction.component_differentiable hu.smooth (hu.row_diff i) (0,1)).comp _
      (Interaction.graph_hasFDerivAt (q.ray y hy).diff).differentiableAt)

include s

theorem v_change (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hy : y ∈ Icc r t) :
    |PlaneEquations.amplitude i U X (y,a) - ε*h| ≤ (I+H*L)*ε^2 := by
  have hh := s.bootstrap.trans s.coeff
  have he := s.pos
  have hp := s.duration ((sub_le_sub_right hy.2 r).trans q.length) (sub_nonneg.mpr hy.1)
  have hb (z : ℝ) (hz : z ∈ Ico r t) :
      ‖fderiv ℝ (PlaneEquations.amplitude i U X) (z,a) (1,0)‖ ≤ H*(ε*ε^p) := by
    rw [Real.norm_eq_abs]
    exact ((hu (q.input s hz)).orders (m := 1) le_rfl (by omega)).2.2
  have hd := along_label (fun _ => q.v_diff) hb hy
  rw [Real.norm_eq_abs] at hd
  refine (abs_sub_le _ _ _).trans ((add_le_add hd q.initWave).trans ?_)
  calc
    _ = I*ε^2 + H*ε*(ε^p*(y-r)) := by ring
    _ ≤ I*ε^2 + H*ε*(L*ε) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = _ := by ring

theorem v_bound (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hy : y ∈ Icc r t) :
    |PlaneEquations.amplitude i U X (y,a)| ≤ (I+(I+H*L)*ε)*ε := by
  have h0 : |ε*h| ≤ ε*I := by
    rw [abs_mul,abs_of_pos s.pos]
    exact mul_le_mul_of_nonneg_left q.profile s.pos.le
  have hb := abs_sub_le (PlaneEquations.amplitude i U X (y,a)) (ε*h) 0
  rw [sub_zero,sub_zero] at hb
  exact hb.trans ((add_le_add (q.v_change s hu hy) h0).trans_eq (by ring))


theorem state_bound (c : Coeff K G) (hy : y ∈ Icc r t) :
    ‖PlaneEquations.pulled U X (y,a) - rest‖ ≤ (I + total G * B * L)*ε := by
  have hG := c.total_nonneg
  have hB := s.bootstrap
  have hp := s.duration ((sub_le_sub_right hy.2 r).trans q.length) (sub_nonneg.mpr hy.1)
  have hd (z : ℝ) (hz : z ∈ Icc r t) :
      DifferentiableAt ℝ (PlaneEquations.pulled U X) (z,a) :=
    (q.sol _ hz).diff.comp _ (Interaction.graph_hasFDerivAt (q.ray _ hz).diff).differentiableAt
  have hb (z : ℝ) (hz : z ∈ Ico r t) :
      ‖fderiv ℝ (PlaneEquations.pulled U X) (z,a) (1,0)‖ ≤ total G * (B*ε^p) := by
    let d := q.input s hz
    rw [((q.ray z (Ico_subset_Icc_self hz)).state (q.sol z (Ico_subset_Icc_self hz))).1]
    have h := sum_bound (r := fun j => factor i j (PlaneEquations.pulled U X (z,a)))
      (w := fun j => PlaneEquations.weak i U X j (z,a)) (c.state _ d.state i)
      (fun j => (d.waves hB le_rfl j).bound 0 (Nat.zero_le _))
    simpa only [factor,smul_smul,mul_comm (PlaneEquations.weak _ _ _ _ _)] using h
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (along_label hd hb hy) q.initState).trans ?_)
  calc
    _ = total G * B * (ε^p * (y-r)) + I*ε := by ring
    _ ≤ total G * B * (L*ε) + I*ε :=
      add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl
    _ = _ := by ring

/-- Use the improved estimate for v in the only term with a single
principal wave. Estimating that term by Bε here would lose the argument. -/
theorem J_derivative (c : Coeff K G) (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hy : y ∈ Ico r t) :
    ‖fderiv ℝ (Interaction.spacing X) (y,a) (1,0)‖ ≤
      G * ((I+(I+H*L)*ε)*ε) + B * (total G * (B*ε^p)) := by
  let d := q.input s hy
  have hs := c.speed _ d.state i
  have hw := sum_bound
    (r := fun j => PlaneEquations.speedDerivative i (PlaneEquations.pulled U X (y,a)) j)
    (w := fun j => PlaneEquations.weak i U X j (y,a))
    (fun j => by rw [Real.norm_eq_abs]; exact hs j)
    (fun j => (d.waves s.bootstrap le_rfl j).bound 0 (Nat.zero_le _))
  simp only [smul_eq_mul,Real.norm_eq_abs, mul_comm (PlaneEquations.weak _ _ _ _ _)] at hw
  rw [((q.ray y (Ico_subset_Icc_self hy)).spacing_eq (q.sol y (Ico_subset_Icc_self hy))),Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hs i) (q.v_bound s hu (Ico_subset_Icc_self hy)) (abs_nonneg _) c.nonneg
  · rw [abs_mul]
    exact mul_le_mul d.J0 hw (abs_nonneg _) s.bootstrap

end Principal

def Jlead (G I L : ℝ) := 1 + G * I * L
def Jerror (G I B H L : ℝ) := I + G*(I+H*L)*L + B^2 * total G * L

theorem Principal.J_bound (q : Principal i U X a r t h b K N p I B L ε)
    (s : Size p I B H L ε) (c : Coeff K G)
    (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hy : y ∈ Icc r t) :
    |Interaction.spacing X (y,a)| ≤ Jlead G I L + Jerror G I B H L * ε := by
  have h₁ := (sub_le_sub_right hy.2 r).trans q.length
  have hp := s.duration h₁ (sub_nonneg.mpr hy.1)
  have hd := along_label (fun z hz => Interaction.spacing_differentiable (q.ray z hz).smooth)
    (fun _ => q.J_derivative s c hu) hy
  rw [Real.norm_eq_abs] at hd
  have h0 := abs_sub_le (Interaction.spacing X (y,a)) 1 0
  rw [sub_zero,sub_zero,abs_one] at h0
  refine h0.trans (add_le_add_right
    ((abs_sub_le _ _ _).trans (add_le_add hd q.initSpacing)) _ |>.trans ?_)
  have hG := c.nonneg
  have ht := c.total_nonneg
  have hB := s.bootstrap
  have hi := s.init
  have hH := hB.trans s.coeff
  have hl := s.length
  have he := s.pos
  calc
    _ = G*(I+(I+H*L)*ε)*(ε*(y-r)) + B^2*total G*(ε^p*(y-r)) + I*ε + 1 := by ring
    _ ≤ G*(I+(I+H*L)*ε)*L + B^2*total G*(L*ε) + I*ε + 1 := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (s.product h₁) (by positivity))
        (mul_le_mul_of_nonneg_left hp (by positivity))) le_rfl) le_rfl
    _ = _ := by unfold Jlead Jerror; ring


variable {u v : ℝ}

/-- A vector version of the crossing estimate. In a foreign strip,
compare the norm of the increment with a multiple of the change of label.
The derivative estimate is imposed on the half-open interval. -/
theorem crossing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : ℝ → E} {D : ℝ} (hD : 0 ≤ D) (huv : u ≤ v)
    (sub : Icc u v ⊆ P.region (some i))
    (der : ∀ y ∈ Icc u v, HasDerivAt F (F' y) y)
    (bound : ∀ y ∈ Ico u v, ‖Interaction.spacing (P.X i) (P.q i y) • F' y‖ ≤ D) :
    ‖F v - F u‖ ≤ D * (2 * P.A / P.δ) := by
  have hu := sub (left_mem_Icc.mpr huv)
  have hv := sub (right_mem_Icc.mpr huv)
  have seg := P.segment i hu.2.1
  let a := fun y => P.sign i * P.lab i y
  let da := fun y => P.sign i * (P.speed P.j y - P.speed i y) /
    Interaction.spacing (P.X i) (P.q i y)
  have hd (y) (hy : y ∈ Icc u v) : HasDerivAt a (da y) y :=
    seg.oriented_derivative (sub hy).1
  let g := fun y => D / P.δ * (a y - a u)
  have hg (y) (hy : y ∈ Icc u v) : HasDerivAt g (D / P.δ * da y) y :=
    ((hd y hy).sub_const (a u)).const_mul _
  have hp := P.gap_pos
  have hb (y) (hy : y ∈ Ico u v) : ‖F' y‖ ≤ D / P.δ * da y := by
    have h := (sub (Ico_subset_Icc_self hy)).1
    have hJ : 0 < Interaction.spacing (P.X i) (P.q i y) := (seg.chart y h).positive
    have he := bound y hy
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hJ,mul_comm] at he
    unfold da
    rw [← mul_div_assoc,le_div_iff₀ hJ]
    exact he.trans (by
      calc
        D = D / P.δ * P.δ := (div_mul_cancel₀ D hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (seg.gap y h) (div_nonneg hD hp.le))
  have hvar : ‖F v - F u‖ ≤ g v :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun y => F y - F u)
      (f' := F') (B := g) (B' := fun y => D / P.δ * da y)
      (fun y hy => ((der y hy).sub_const (F u)).continuousAt.continuousWithinAt)
      (fun y hy => ((der y (Ico_subset_Icc_self hy)).sub_const (F u)).hasDerivWithinAt)
      (by simp [g])
      (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hg y (Ico_subset_Icc_self hy)).hasDerivWithinAt) hb
      (right_mem_Icc.mpr huv)
  have hla (y) (hy : y ∈ P.region (some i)) : |a y| ≤ P.A := by
    rw [show a y = _ from rfl,abs_mul,seg.sign,one_mul]
    exact hy.2.2
  have ha : a v - a u ≤ 2 * P.A := by
    linarith [(abs_le.mp (hla v hv)).2, (abs_le.mp (hla u hu)).1]
  exact hvar.trans ((mul_le_mul_of_nonneg_left ha (div_nonneg hD hp.le)).trans_eq
    (by ring))

/-- We use the physical state on both sides of a wall. No multiplier
occurs and a zero length terminal piece contributes zero. -/
theorem partition_sum {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {F : ℝ → E} {k l : Code} {D : ℝ}
    (path : P.Partition n u k l)
    (piece : ∀ k s t, s ≤ t → Icc s t ⊆ P.region k → ‖F t - F s‖ ≤ D) :
    ‖F P.b - F u‖ ≤ (n+1:ℝ)*D := by
  induction path with
  | last hs hsub => simpa using piece _ _ _ hs hsub
  | cut hst _ hsub _ _ ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ih (piece _ _ _ hst.le hsub)).trans_eq ?_)
    push_cast
    ring

def derivative (P : Track) (U : Profile) (t : ℝ) :=
  fderiv ℝ U (P.z t) (1,P.speed P.j t)

/-- Multiplying by J controls the principal component as v, while all
other components already obey the weak bound in the chart. -/
theorem weighted (f : Flow P U b K) (c : Coeff K G) (ht : t ∈ Icc P.a P.b)
    {J M : ℝ} (hw : ∀ j, |J * w mhd j U (P.z t)| ≤ M) :
    ‖J • derivative P U t‖ ≤ total G * M := by
  rw [derivative,state_diff (f.regular ht), Finset.smul_sum, f.speeds _ _ ht]
  simp only [smul_smul J,one_mul]
  exact sum_bound (c.state _ (f.states t ht) P.j) hw

theorem ray_deriv (f : Flow P U b K) (ht : t ∈ Icc P.a P.b) :
    HasDerivAt (fun y => U (P.z y)) (derivative P U t) t :=
  (f.physical t ht).diff.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (f.ray t ht))

def outsideCost (G B L : ℝ) := total G * B * L
def insideCost (G B A δ : ℝ) := total G * (B+B^2) * (2*A/δ)
def pathCost (G B L A δ : ℝ) := max (outsideCost G B L) (insideCost G B A δ)

theorem outside (f : RawPrior P U b K N p I B L A δ ε) (c : Coeff K G)
    (s : Size p I B H L ε) (huv : u ≤ v) (sub : Icc u v ⊆ P.region none) :
    ‖U (P.z v) - U (P.z u)‖ ≤ outsideCost G B L * ε := by
  have ha := (sub (left_mem_Icc.mpr huv)).1.1
  have hv := (sub (right_mem_Icc.mpr huv)).1.2
  have hp := s.duration ((sub_le_sub hv ha).trans f.length) (sub_nonneg.mpr huv)
  have hb (y) (hy : y ∈ Ico u v) : ‖derivative P U y‖ ≤ total G * (B*ε^p) := by
    have ht := sub (Ico_subset_Icc_self hy)
    simpa only [one_smul] using weighted f.toFlow c ht.1 (J := 1) (M := B*ε^p)
      (fun j => by rw [one_mul]; exact f.outside _ ht (hy.2.trans_le hv) j 0 (Nat.zero_le _))
  refine (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y hy => (ray_deriv f.toFlow (sub hy).1).hasDerivWithinAt) hb v
    (right_mem_Icc.mpr huv)).trans ?_
  calc
    _ = total G * B * (ε^p*(v-u)) := by ring
    _ ≤ total G * B * (L*ε) := mul_le_mul_of_nonneg_left hp
      (mul_nonneg c.total_nonneg s.bootstrap)
    _ = _ := by unfold outsideCost; ring


theorem inside (f : RawPrior P U b K N p I B L A δ ε) (c : Coeff K G)
    (s : Size p I B H L ε) (huv : u ≤ v) (sub : Icc u v ⊆ P.region (some i)) :
    ‖U (P.z v) - U (P.z u)‖ ≤ insideCost G B A δ * ε := by
  have hv := (sub (right_mem_Icc.mpr huv)).1.2
  have hB := s.bootstrap
  have he := s.pos
  have hG := c.total_nonneg
  have hb (y) (hy : y ∈ Ico u v) :
      ‖Interaction.spacing (P.X i) (P.q i y) • derivative P U y‖ ≤
        total G * ((B+B^2)*ε) := by
    have ht := sub (Ico_subset_Icc_self hy)
    have r := f.inside i _ ht (hy.2.trans_le hv)
    refine weighted f.toFlow c ht.1 ?_
    intro j
    rw [← Ray.physical_point ht.2.1 ht.1,add_mul]
    by_cases e : j = i
    · subst j
      exact r.v0.trans (le_add_of_nonneg_right (by positivity))
    · have hw : |w mhd j U (Interaction.graph (P.X i) (P.q i y))| ≤ B*ε^p :=
        r.W0 j e 0 (Nat.zero_le _)
      rw [abs_mul]
      refine (mul_le_mul r.J0 hw (abs_nonneg _) hB).trans ?_
      calc
        _ ≤ B*(B*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.one hB) hB
        _ = B^2*ε := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine (crossing (by positivity : 0 ≤ total G * ((B+B^2)*ε)) huv sub
    (fun y hy => ray_deriv f.toFlow (sub hy).1) hb).trans_eq ?_
  rw [f.width,f.margin,insideCost]
  ring

def stateCost (G I B L A δ : ℝ) := I + 9 * pathCost G B L A δ

theorem cost_ge (c : Coeff K G) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    I + total G * B * L ≤ stateCost G I B L A δ := by
  have hG := c.total_nonneg
  have h₁ : 0 ≤ outsideCost G B L := by unfold outsideCost; positivity
  have h₂ : outsideCost G B L ≤ pathCost G B L A δ := le_max_left _ _
  exact add_le_add le_rfl (h₂.trans (le_mul_of_one_le_left (h₁.trans h₂) (by norm_num)))

/-- The initial state is required only at the physical foot of the ray,
including when that foot lies in a foreign strip. No bootstrap estimate
of a wave at the terminal point is used. -/
theorem ray_state (f : RawPrior P U b K N p I B L A δ ε) (c : Coeff K G)
    (s : Size p I B H L ε) (hi : ‖U (P.z P.a) - rest‖ ≤ I*ε) :
    ‖U (P.z P.b) - rest‖ ≤ stateCost G I B L A δ * ε := by
  have hG := c.total_nonneg
  have hB := s.bootstrap
  have he := s.pos
  have hL := s.length
  have hn : 0 ≤ pathCost G B L A δ * ε :=
    mul_nonneg (le_max_of_le_left (by unfold outsideCost; positivity)) he.le
  obtain ⟨v,hv⟩ := P.cover (right_mem_Icc.mpr P.order)
  obtain ⟨k,n,hn',path⟩ := P.partition hv
  have hc : n ≤ 8 := hn'.trans (by decide)
  have hb (k : Code) (u v : ℝ) (huv : u ≤ v) (sub : Icc u v ⊆ P.region k) :
      ‖U (P.z v) - U (P.z u)‖ ≤ pathCost G B L A δ * ε := by
    cases k with
    | none =>
      exact (outside f c s huv sub).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
    | some i =>
      exact (inside f c s huv sub).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  have hw := partition_sum (F := U ∘ P.z) path hb
  have hd : (n:ℝ)+1 ≤ 9 := by exact_mod_cast (show n+1 ≤ 9 by omega)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hw.trans (mul_le_mul_of_nonneg_right hd hn)) hi).trans_eq ?_)
  unfold stateCost
  ring


/-- To supply `Flow.states` on the closed ray it suffices to control
the state on the open past. The initial datum is needed separately
only when the final point is already on the initial slice. -/
theorem closed_states (hc : IsClosed K)
    (sol : ∀ y ∈ Icc P.a P.b, PlaneEquations.SolutionAt b U (P.z y))
    (ray : ∀ y ∈ Icc P.a P.b, HasDerivAt P.Y (P.speed P.j y) y)
    (start : U (P.z P.a) ∈ K) (past : ∀ y ∈ Ico P.a P.b, U (P.z y) ∈ K) :
    ∀ y ∈ Icc P.a P.b, U (P.z y) ∈ K := by
  rcases P.order.eq_or_lt with he|hlt
  · intro y hy
    rw [le_antisymm (hy.2.trans_eq he.symm) hy.1]
    exact start
  have h : MapsTo (U ∘ P.z) (Ico P.a P.b) K := fun y hy => past y hy
  have cont : ContinuousOn (U ∘ P.z) (closure (Ico P.a P.b)) := by
    rw [closure_Ico hlt.ne]
    intro y hy
    exact ((sol y hy).diff.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id' y).prodMk (ray y hy))).continuousAt.continuousWithinAt
  have h' := h.closure_of_continuousOn cont
  rw [hc.closure_eq,closure_Ico hlt.ne] at h'
  exact fun _ hy => h' hy

/-- This threshold for the bootstrap constant is independent of B and ε.
The weak entrance bound includes all changes of derivatives. -/
def baseline (N : ℕ) (I G L : ℝ) := max (lead N I) (max I (Jlead G I L))

/-- The four kinds of terminal estimates used at a possible first loss
of a bound. A terminal label on a wall may be tested in both charts. -/
structure Improvement (R G : ℝ) (N p : ℕ) (I B H C L A δ ε b : ℝ) (U : Profile) : Prop where
  entry : I*ε < R
  principal : ∀ i X a r t h,
    Principal i U X a r t h b (Metric.closedBall rest R) N p I B L ε →
      |PlaneEquations.amplitude i U X (t,a) - ε*h| ≤ (I+H*L)*ε^2 ∧
      |PlaneEquations.amplitude i U X (t,a)| < B*ε ∧
      |Interaction.spacing X (t,a)| ≤ Jlead G I L + Jerror G I B H L * ε ∧
      |Interaction.spacing X (t,a)| < B ∧
      ‖PlaneEquations.pulled U X (t,a) - rest‖ ≤ stateCost G I B L A δ * ε ∧
      PlaneEquations.pulled U X (t,a) ∈ Metric.ball rest R
  state : ∀ P, RawPrior P U b (Metric.closedBall rest R) N p I B L A δ ε →
    ‖U (P.z P.a) - rest‖ ≤ I*ε →
      ‖U (P.z P.b) - rest‖ ≤ stateCost G I B L A δ * ε ∧ U (P.z P.b) ∈ Metric.ball rest R
  weak : ∀ T : Set Track, Covered T →
    (∀ P ∈ T, RawPrior P U b (Metric.closedBall rest R) N p I B L A δ ε) →
    ∀ m ≤ N, ∀ P ∈ T, ∀ k, P.b ∈ P.region k →
      |P.value mhd U m k P.b| ≤ lead N I * ε^p + C * ε^(p+1) ∧
      |P.value mhd U m k P.b| < B * ε^p

/-- Simultaneous strict improvements for every choice of bootstrap
constant above the baseline. First choose the state radius and G. Then
fix the entrance, length and geometric bounds before choosing B, the
auxiliary constants and finally the smallness threshold. -/
theorem joint_bootstrap :
    ∃ R G : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      Coeff (Metric.closedBall rest R) G ∧
      ∀ (N : ℕ) (I L A δ : ℝ), 0 ≤ I → 0 ≤ L → 0 < A → 0 < δ →
      ∀ B, baseline N I G L < B →
      ∃ H C ε₀ : ℝ, B ≤ H ∧ 0 ≤ C ∧ 0 < ε₀ ∧
        ∀ (p : ℕ) (ε b : ℝ) (U : Profile), 2 ≤ p → 0 < ε → ε < ε₀ →
          Improvement R G N p I B H C L A δ ε b U := by
  obtain ⟨R,hr,ho,hw⟩ := raw_weak_bootstrap
  obtain ⟨G,c⟩ := compact_coeff (isCompact_closedBall rest R) ho
  refine ⟨R,G,hr,ho,c,?_⟩
  intro N I L A δ hi hl ha hd B hB
  obtain ⟨hwb,hvb,hjb⟩ := (show lead N I < B ∧ I < B ∧ Jlead G I L < B by
    simpa only [baseline,max_lt_iff] using hB)
  have hb := hi.trans hvb.le
  obtain ⟨H,hh,hu⟩ := PureTime.uniform (isCompact_closedBall rest R) ho hb N
  obtain ⟨C,ew,hc,ewp,w⟩ := hw N I B hi hwb L A δ hl ha hd
  obtain ⟨ev,evp,v⟩ := threshold hb hvb (I+H*L)
  obtain ⟨ej,ejp,j⟩ := threshold hb hjb (Jerror G I B H L)
  obtain ⟨es,esp,st⟩ := threshold hr.le hr (stateCost G I B L A δ)
  refine ⟨H,C,min ew (min ev (min ej es)),hh,hc,
    lt_min ewp (lt_min evp (lt_min ejp esp)),?_⟩
  intro p ε b U hp he he'
  obtain ⟨hew,hev,hej,hes⟩ := (show ε < ew ∧ ε < ev ∧ ε < ej ∧ ε < es by
    simpa only [lt_min_iff] using he')
  obtain ⟨hs,_,hv⟩ := v ε he hev
  have hj := (j ε he hej).2.2
  have hst : stateCost G I B L A δ * ε < R := by
    simpa only [zero_add] using (st ε he hes).2.2
  have s : Size p I B H L ε := ⟨hp,hi,hb,hh,hl,he,hs⟩
  have hG := c.total_nonneg
  have h₀ : I ≤ stateCost G I B L A δ :=
    (le_add_of_nonneg_right (by positivity)).trans (cost_ge c hb hl)
  refine ⟨(mul_le_mul_of_nonneg_right h₀ he.le).trans_lt hst,
    ?_,?_,fun T => w p ε b U T hp he hew⟩
  · intro i X a r t h q
    have ht := right_mem_Icc.mpr q.order
    have hJ := q.J_bound s c hu ht
    have hU := (q.state_bound s c ht).trans (mul_le_mul_of_nonneg_right
      (cost_ge (A := A) (δ := δ) c hb hl) he.le)
    refine ⟨q.v_change s hu ht,(q.v_bound s hu ht).trans_lt (mul_lt_mul_of_pos_right hv he),
      hJ,hJ.trans_lt hj,hU,?_⟩
    rw [Metric.mem_ball,dist_eq_norm]
    exact hU.trans_lt hst
  · intro P f h₀
    have hU := ray_state f c s h₀
    refine ⟨hU,?_⟩
    rw [Metric.mem_ball,dist_eq_norm]
    exact hU.trans_lt hst

end
end MHDFourCusp.StrongEstimate
