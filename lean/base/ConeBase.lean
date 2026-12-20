import RegComparison
import Step

/-!
# A cell whose two longitudinal ends move inward

The transverse periods stay fixed. The final cell has positive
widths, and any intermediate cell contains a translate of it
through each of its points.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {k : Fin (n+1)}
  {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D} {u v : D → E}

/-- The two coordinate functionals specify physical time and position. -/
structure Cone (lo up : Point n) (e : κ → D) (t : κ) (σ : Fin (n+1) → κ)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (k : Fin (n+1)) (a b : ℝ) where
  cell : CellData lo up e t σ o L
  π : D →L[ℝ] ℝ
  ρ : D →L[ℝ] ℝ
  space : ∀ τ z, π (o τ + L z) = z k
  clock : ∀ τ z, ρ (o τ + L z) = τ
  pt : π (e t) = 0
  rt : ρ (e t) = 1
  ν : ℝ
  nonneg : 0 ≤ ν
  times : a ≤ b
  wide : lo k + ν*(b-a) < up k - ν*(b-a)

namespace Cone

variable (d : Cone lo up e t σ o L k a b)

def left (τ : ℝ) : Point n := fun i => if i=k then lo k + d.ν*(τ-a) else lo i
def right (τ : ℝ) : Point n := fun i => if i=k then up k - d.ν*(τ-a) else up i

omit [DecidableEq κ] [Fintype κ] in
theorem start : d.left a = lo ∧ d.right a = up := by
  constructor <;> funext i <;> by_cases h : i = k <;> simp [left,right,h]

omit [DecidableEq κ] [Fintype κ] in
theorem nested {τ s : ℝ} (h : τ ≤ s) : d.left τ ≤ d.left s ∧ d.right s ≤ d.right τ := by
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right h a) d.nonneg
  constructor <;> intro i <;> by_cases he : i = k <;> simp [left,right,he,hh]
  linarith only [hh]

omit [DecidableEq κ] [Fintype κ] in
theorem outer {τ : ℝ} (h : a ≤ τ) : lo ≤ d.left τ ∧ d.right τ ≤ up := by
  simpa only [d.start.1,d.start.2] using d.nested h

omit [DecidableEq κ] [Fintype κ] in
theorem widths {τ : ℝ} (h : τ ≤ b) : ∀ i, d.left τ i < d.right τ i := by
  intro i
  refine ((d.nested h).1 i).trans_lt (lt_of_lt_of_le ?_ ((d.nested h).2 i))
  by_cases hi : i = k
  · simpa [left,right,hi] using d.wide
  · simpa [left,right,hi] using d.cell.widths i

omit [DecidableEq κ] [Fintype κ] in
theorem inside {τ : ℝ} {z : Point n} (hz : z ∈ Icc lo up) :
    z ∈ Icc (d.left τ) (d.right τ) ↔
      lo k + d.ν*(τ-a) ≤ z k ∧ z k ≤ up k - d.ν*(τ-a) := by
  constructor
  · intro h
    simpa [left,right] using And.intro (h.1 k) (h.2 k)
  · intro h
    constructor
    · intro i
      by_cases hi : i = k
      · simpa [left,hi] using h.1
      · simpa [left,hi] using hz.1 i
    · intro i
      by_cases hi : i = k
      · simpa [right,hi] using h.2
      · simpa [right,hi] using hz.2 i

omit [DecidableEq κ] [Fintype κ] in
theorem motion : Continuous d.left ∧ Continuous d.right := by
  constructor <;> apply continuous_pi <;> intro i <;> by_cases hi : i = k <;>
    simp only [left,right,hi,if_true,if_false] <;> fun_prop

omit [DecidableEq κ] [Fintype κ] in
theorem spatial (i : Fin (n+1)) :
    d.π (e (σ i)) = (if i=k then 1 else 0) ∧ d.ρ (e (σ i)) = 0 := by
  have p := d.space a (Pi.single i 1)
  have r := d.clock a (Pi.single i 1)
  have p₀ := d.space a 0
  have r₀ := d.clock a 0
  simp only [map_zero,add_zero,Pi.zero_apply] at p₀ r₀
  rw [map_add,p₀,zero_add,d.cell.normal] at p
  rw [map_add,r₀,d.cell.normal] at r
  exact ⟨by simpa [Pi.single_apply,eq_comm] using p, by linarith⟩

/-- Only transverse periods occur here. -/
def Transverse (lo up : Point n) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (k : Fin (n+1)) (a b : ℝ) (u v : D → E) : Prop :=
  ∀ τ ∈ Icc a b, ∀ j, j ≠ k → ∀ z w, StripNorm.cellPair lo up j z w →
    let p := liftCell lo up o L τ w - liftCell lo up o L τ z
    Function.Periodic u p ∧ Function.Periodic v p

def movingMass (N : ℕ) (u v : D → E) (τ : ℝ) :=
  mass e t N (d.left τ) (d.right τ) o L u v τ

theorem start_mass (N : ℕ) (u v : D → E) :
    d.movingMass N u v a = mass e t N lo up o L u v a := by
  rw [movingMass,d.start.1,d.start.2]

end Cone

namespace System
variable (s : System e t σ C B F K N)

/-- A speed can be fixed using just the principal states. -/
def Speed (k : Fin (n+1)) (ν : ℝ) : Prop :=
  ∀ w ∈ s.W, ∀ p, |F k w p p| ≤ ν * B w p p

omit [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem speed_exists (k : Fin (n+1)) : ∃ ν : ℝ, 0 < ν ∧ s.Speed k ν := by
  obtain ⟨R,hR,bound⟩ := coeff_compact s.compact (s.hF k)
  refine ⟨(1+R)/s.lower, div_pos (by positivity) s.pos, ?_⟩
  intro w hw p
  have q := (bound w hw).1.trans (le_add_of_nonneg_left zero_le_one)
  calc
    |F k w p p| ≤ ‖F k w‖ * ‖p‖ * ‖p‖ := by
      simpa only [Real.norm_eq_abs] using (F k w).le_opNorm₂ p p
    _ ≤ (1+R) * ‖p‖ ^ 2 := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q (norm_nonneg _)) (norm_nonneg _)
    _ = (1+R)/s.lower * (s.lower * ‖p‖ ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ s.pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.metric w hw p).1
      (div_nonneg (by positivity) s.pos.le)

end System

theorem total_flux {ν : ℝ} {x : D}
    (h : ∀ p, |F k (u x) p p| ≤ ν * B (u x) p p) :
    |total e t N (F k) u v x| ≤ ν * total e t N B u v x := by
  unfold total
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h _)

theorem total_translate {x y : D} (hu : Function.Periodic u (y-x))
    (hv : Function.Periodic v (y-x)) :
    total e t N B u v x = total e t N B u v y := by
  let p := y-x
  have hp : x + p = y := by unfold p; abel
  have eq : u-v = fun w => (u-v) (w+p) := by
    funext w
    exact (congrArg₂ (· - ·) (hu w) (hv w)).symm
  have hv₀ : u (x+p) = u x := hu _
  rw [hp] at hv₀
  refine Finset.sum_congr rfl ?_
  intro α _
  have hd : mixed e α (u-v) x = mixed e α (u-v) (x+p) :=
    congrFun ((congrArg (mixed e α) eq).trans (StripNorm.mixed_translate e α (u-v) p)) x
  rw [hp] at hd
  unfold pair
  rw [hd,hv₀]

end
end Cusp.Reg

/-!
# A cutoff on two moving faces

Each face travels inward with speed ν. A bound on the normal energy
flux controls each derivative of the cutoff with its own sign. The
constant in the differential inequality is independent of the scale N.
-/
namespace Cusp.Reg
open Chain Localize
open scoped ContDiff
noncomputable section

def coneStep (x : ℝ) : ℝ :=
  flatPower 0 x / (flatPower 0 x + flatPower 0 (1 - x))

theorem coneStep_den (x : ℝ) : 0 < flatPower 0 x + flatPower 0 (1 - x) := by
  rcases le_or_gt x 0 with h | h
  · exact add_pos_of_nonneg_of_pos (flat_zero_nonneg _) (flat_zero_pos (by linarith))
  · exact add_pos_of_pos_of_nonneg (flat_zero_pos h) (flat_zero_nonneg _)

theorem coneStep_nonneg (x : ℝ) : 0 ≤ coneStep x :=
  div_nonneg (flat_zero_nonneg _) (coneStep_den _).le

theorem coneStep_le_one (x : ℝ) : coneStep x ≤ 1 :=
  (div_le_one (coneStep_den x)).mpr (le_add_of_nonneg_right (flat_zero_nonneg _))

theorem coneStep_zero {x : ℝ} (hx : x ≤ 0) : coneStep x = 0 := by
  rw [coneStep, flatPower_nonpos hx, zero_div]

theorem coneStep_one {x : ℝ} (hx : 1 ≤ x) : coneStep x = 1 := by
  have hp := zero_lt_one.trans_le hx
  rw [coneStep, flatPower_nonpos (sub_nonpos.mpr hx), add_zero, div_self (flat_zero_pos hp).ne']

theorem coneStep_smooth : ContDiff ℝ ∞ coneStep := by
  have h := flatPower_smooth 0
  exact h.div (h.add (h.comp (contDiff_const.sub contDiff_id))) (fun x => (coneStep_den x).ne')

theorem coneStep_deriv_nonneg (x : ℝ) : 0 ≤ deriv coneStep x := by
  have h (s : ℝ) : HasDerivAt (flatPower 0) (flatPower 2 s) s := by
    simpa only [Nat.cast_zero,zero_mul,sub_zero] using flatPower_deriv 0 s
  have hp (s : ℝ) : 0 ≤ flatPower 2 s := by
    rcases le_or_gt s 0 with hs | hs
    · exact (flatPower_nonpos hs 2).ge
    · rw [flatPower_positive hs]
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hr : HasDerivAt (fun s => flatPower 0 (1-s)) (-(flatPower 2 (1-x))) x := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (h (1-x)).comp x ((hasDerivAt_id' x).const_sub (1:ℝ))
  have d := (h x).div ((h x).add hr) (coneStep_den x).ne'
  unfold coneStep
  rw [d.deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  have hsum := add_nonneg (mul_nonneg (hp x) (flat_zero_nonneg (1-x)))
    (mul_nonneg (flat_zero_nonneg x) (hp (1-x)))
  exact hsum.trans_eq (by ring)

variable {D κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def gate (π ρ : D →L[ℝ] ℝ) (a l r ν : ℝ) (N : ℕ) (x : D) : ℝ :=
  coneStep ((N:ℝ) * (π x - (l + ν*(ρ x-a)))) *
    coneStep ((N:ℝ) * ((r - ν*(ρ x-a)) - π x))

theorem gate_nonneg (π ρ : D →L[ℝ] ℝ) (a l r ν : ℝ) (N : ℕ) (x : D) :
    0 ≤ gate π ρ a l r ν N x :=
  mul_nonneg (coneStep_nonneg _) (coneStep_nonneg _)

theorem gate_smooth (π ρ : D →L[ℝ] ℝ) (a l r ν : ℝ) (N : ℕ) :
    ContDiff ℝ 1 (gate π ρ a l r ν N) := by
  have h : ContDiff ℝ 1 coneStep := coneStep_smooth.of_le (by simp)
  have hv : ContDiff ℝ 1 (fun x => ν*(ρ x-a)) :=
    contDiff_const.mul (ρ.contDiff.sub contDiff_const)
  exact (h.comp (contDiff_const.mul (π.contDiff.sub (contDiff_const.add hv)))).mul
    (h.comp (contDiff_const.mul ((contDiff_const.sub hv).sub π.contDiff)))

/-- Both moving faces contribute a nonnegative multiple of their
inward distance derivative, even when their transition regions overlap. -/
theorem gate_rates (π ρ : D →L[ℝ] ℝ) (a l r ν : ℝ) (N : ℕ) (x : D) (e : κ → D) :
    ∃ L R : ℝ, 0 ≤ L ∧ 0 ≤ R ∧ ∀ i,
    directional e i (gate π ρ a l r ν N) x =
      L * (π (e i) - ν * ρ (e i)) + R * (-(ν * ρ (e i)) - π (e i)) := by
  let u := fun y => (N:ℝ) * (π y - (l + ν*(ρ y-a)))
  let v := fun y => (N:ℝ) * ((r - ν*(ρ y-a)) - π y)
  have hd : HasFDerivAt (fun y => ν*(ρ y-a)) (ν • ρ) x :=
    (ρ.hasFDerivAt.sub_const a).const_mul ν
  have hu : HasFDerivAt u ((N:ℝ) • (π - ν • ρ)) x :=
    (π.hasFDerivAt.sub (hd.const_add l)).const_mul _
  have hv : HasFDerivAt v ((N:ℝ) • (-(ν • ρ) - π)) x :=
    ((hd.const_sub r).sub π.hasFDerivAt).const_mul _
  have hw : Differentiable ℝ coneStep := coneStep_smooth.differentiable (by simp)
  have hl := (hw (u x)).hasDerivAt.comp_hasFDerivAt x hu
  have hr := (hw (v x)).hasDerivAt.comp_hasFDerivAt x hv
  refine ⟨coneStep (v x) * deriv coneStep (u x) * N,
    coneStep (u x) * deriv coneStep (v x) * N,
    mul_nonneg (mul_nonneg (coneStep_nonneg _) (coneStep_deriv_nonneg _)) (Nat.cast_nonneg _),
    mul_nonneg (mul_nonneg (coneStep_nonneg _) (coneStep_deriv_nonneg _)) (Nat.cast_nonneg _),?_⟩
  intro i
  refine (DFunLike.congr_fun (hl.mul hr).fderiv (e i)).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, Function.comp_apply]
  ring

variable {e : κ → D} {x : D}

theorem gate_product (i : κ) {w f : D → ℝ}
    (hw : ContDiffAt ℝ 1 w x) (hf : ContDiffAt ℝ 1 f x) :
    directional e i (w * f) x =
      w x * directional e i f x + directional e i w x * f x := by
  have h := (hw.differentiableAt le_rfl).hasFDerivAt.mul
    (hf.differentiableAt le_rfl).hasFDerivAt
  refine (DFunLike.congr_fun h.fderiv (e i)).trans ?_
  change w x * directional e i f x + f x * directional e i w x = _
  rw [mul_comm (f x)]

variable {n : ℕ} {t : κ} {σ : Fin (n+1) → κ} {π ρ : D →L[ℝ] ℝ}
  {a l r ν H : ℝ} {N : ℕ} {E : D → ℝ} {F : Fin (n+1) → D → ℝ}

theorem gate_balance (k : Fin (n+1))
    (pt : π (e t) = 0) (rt : ρ (e t) = 1)
    (ps : ∀ i, π (e (σ i)) = if i=k then 1 else 0) (rs : ∀ i, ρ (e (σ i)) = 0)
    (hE : ContDiffAt ℝ 1 E x) (hF : ∀ i, ContDiffAt ℝ 1 (F i) x)
    (hflux : |F k x| ≤ ν * E x)
    (hpt : directional e t E x + (∑ i, directional e (σ i) (F i) x) ≤ H * E x) :
    directional e t (gate π ρ a l r ν N * E) x +
      (∑ i, directional e (σ i) (gate π ρ a l r ν N * F i) x) ≤
      H * (gate π ρ a l r ν N * E) x := by
  let W := gate π ρ a l r ν N
  have hw : ContDiffAt ℝ 1 W x := (gate_smooth π ρ a l r ν N).contDiffAt
  obtain ⟨L,R,hL,hR,d⟩ := gate_rates π ρ a l r ν N x e
  change ∀ i, directional e i W x = L * (π (e i) - ν * ρ (e i)) +
    R * (-(ν * ρ (e i)) - π (e i)) at d
  have wt : directional e t W x = -(L+R)*ν := by
    rw [d t,pt,rt]
    ring
  have wx : directional e (σ k) W x = L-R := by
    rw [d (σ k),ps,rs,if_pos rfl]
    ring
  have single : (∑ i, directional e (σ i) W x * F i x) = (L-R) * F k x := by
    rw [Finset.sum_eq_single k]
    · rw [wx]
    · intro j _ hj
      rw [d (σ j),ps,rs,if_neg hj]
      ring
    · exact fun hn => (hn (Finset.mem_univ k)).elim
  have hl : L * (F k x - ν * E x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr ((le_abs_self _).trans hflux))
  have hr : R * (-F k x - ν * E x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr ((neg_le_abs _).trans hflux))
  change directional e t (W * E) x + (∑ i, directional e (σ i) (W * F i) x) ≤ H * (W * E) x
  rw [gate_product (e := e) t hw hE, Finset.sum_congr rfl (fun i _ =>
    gate_product (e := e) (σ i) hw (hF i)), Finset.sum_add_distrib, ← Finset.mul_sum,
    single, wt, Pi.mul_apply]
  calc
    _ = W x * (directional e t E x + ∑ i, directional e (σ i) (F i) x) +
        (L * (F k x - ν * E x) + R * (-F k x - ν * E x)) := by ring
    _ ≤ W x * (H * E x) := (add_le_of_nonpos_right (add_nonpos hl hr)).trans
      (mul_le_mul_of_nonneg_left hpt (gate_nonneg π ρ a l r ν N x))
    _ = H * (W x * E x) := mul_left_comm _ _ _

end
end Cusp.Reg

/-!
# Convergence of the two moving cutoffs

We integrate on the original cell. The two exceptional coordinate
hyperplanes have zero volume. Away from them the product of cutoffs
is eventually equal to the indicator of the smaller cell.
-/
namespace Cusp.Reg
open Set Filter MeasureTheory Strip
open scoped Topology
noncomputable section

variable {n : ℕ} {lo up l r : Point n} {η : ℝ → ℝ} {f : Point n → ℝ}

theorem gate_limit_on (k : Fin (n+1)) (hη : Continuous η)
    (hη0 : ∀ s, s ≤ 0 → η s = 0) (hη1 : ∀ s, 1 ≤ s → η s = 1)
    (hl : lo ≤ l) (hr : r ≤ up) (hlr : l ≤ r)
    (same : ∀ j, j ≠ k → l j = lo j ∧ r j = up j)
    (hf : ContinuousOn f (Icc lo up)) :
    Tendsto (fun N : ℕ => ∫ z, (η ((N:ℝ)*(z.val k - l k)) * η ((N:ℝ)*(r k-z.val k))) *
      f z.val ∂Cell.cellVolume lo up) atTop (𝓝 (∫ z, f z.val ∂Cell.cellVolume l r)) := by
  let μ := (volume : Measure (Point n)).restrict (Icc lo up)
  let F := fun (N : ℕ) (z : Point n) => (η ((N:ℝ)*(z k-l k)) * η ((N:ℝ)*(r k-z k))) * f z
  have sub : Icc l r ⊆ Icc lo up := (Icc_subset_Icc_iff hlr).mpr ⟨hl,hr⟩
  have target : (∫ z, (Icc l r).indicator f z ∂μ) = ∫ z, f z.val ∂Cell.cellVolume l r := by
    unfold μ Cell.cellVolume
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset sub,
      integral_subtype_comap measurableSet_Icc f]
  have source (N : ℕ) : (∫ z, F N z ∂μ) =
      ∫ z, F N z.val ∂Cell.cellVolume lo up :=
    (integral_subtype_comap measurableSet_Icc (F N)).symm
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hη.continuousOn
  have hb (s : ℝ) : ‖η s‖ ≤ max B 1 := by
    rcases le_or_gt s 0 with h|h
    · rw [hη0 _ h, norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
    rcases le_or_gt 1 s with h'|h'
    · rw [hη1 _ h', norm_one]
      exact le_max_right _ _
    exact (hB s ⟨h.le,h'.le⟩).trans (le_max_left _ _)
  have integ : Integrable f μ := hf.integrableOn_compact isCompact_Icc
  have hc (N : ℕ) : ContinuousOn (F N) (Icc lo up) := by
    have hk : Continuous (fun z : Point n => z k) := continuous_apply k
    exact ((hη.comp (continuous_const.mul (hk.sub continuous_const))).mul
      (hη.comp (continuous_const.mul (continuous_const.sub hk)))).continuousOn.mul hf
  have full (a : ℝ) (ha : 0 < a) : ∀ᶠ N : ℕ in atTop, η ((N:ℝ)*a) = 1 := by
    obtain ⟨m,hm⟩ := exists_nat_gt (1/a)
    filter_upwards [eventually_ge_atTop m] with N hN
    exact hη1 _ ((div_le_iff₀ ha).mp (hm.le.trans (Nat.cast_le.mpr hN)))
  have away (b : ℝ) : ∀ᵐ z ∂μ, z k ≠ b :=
    ae_restrict_of_ae (Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) k b)
  have lim : Tendsto (fun N => ∫ z, F N z ∂μ) atTop (𝓝 (∫ z, (Icc l r).indicator f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => (max B 1 * max B 1) * ‖f z‖)
      (fun N => ((hc N).integrableOn_compact isCompact_Icc).aestronglyMeasurable)
      (integ.norm.const_mul _) ?_ ?_
    · intro N
      refine ae_of_all μ fun z => ?_
      unfold F
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hb _) (hb _) (norm_nonneg _) (zero_le_one.trans (le_max_right _ _)))
        (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := lo) (b := up)),
        away (l k), away (r k)] with z hz hl' hr'
      by_cases hz' : z ∈ Icc l r
      · rw [indicator_of_mem hz']
        refine (tendsto_const_nhds (x := f z)).congr' ?_
        filter_upwards [full _ (sub_pos.mpr ((hz'.1 k).lt_of_ne (Ne.symm hl'))),
          full _ (sub_pos.mpr ((hz'.2 k).lt_of_ne hr'))] with N h₁ h₂
        simp only [F,h₁,h₂,one_mul]
      · rw [indicator_of_not_mem hz']
        refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
        refine Eventually.of_forall fun N => ?_
        by_cases left : l k ≤ z k
        · have right : r k < z k := by
            apply lt_of_not_ge
            intro h
            refine hz' ⟨fun j => ?_, fun j => ?_⟩
            · by_cases he : j = k
              · exact he.symm ▸ left
              rw [(same j he).1]
              exact hz.1 j
            · by_cases he : j = k
              · exact he.symm ▸ h
              rw [(same j he).2]
              exact hz.2 j
          simp only [F, hη0 _ (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N)
            (sub_nonpos.mpr right.le)), mul_zero, zero_mul]
        · simp only [F, hη0 _ (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N)
            (sub_nonpos.mpr (le_of_not_ge left))), zero_mul]
  rw [target] at lim
  exact lim.congr' (Eventually.of_forall source)

theorem gate_limit (k : Fin (n+1)) (hη : Continuous η)
    (hη0 : ∀ s, s ≤ 0 → η s = 0) (hη1 : ∀ s, 1 ≤ s → η s = 1)
    (hl : lo ≤ l) (hr : r ≤ up) (hlr : l ≤ r)
    (same : ∀ j, j ≠ k → l j = lo j ∧ r j = up j)
    (hf : Continuous f) :
    Tendsto (fun N : ℕ => ∫ z, (η ((N:ℝ)*(z.val k-l k)) * η ((N:ℝ)*(r k-z.val k))) *
      f z.val ∂Cell.cellVolume lo up) atTop (𝓝 (∫ z, f z.val ∂Cell.cellVolume l r)) :=
  gate_limit_on k hη hη0 hη1 hl hr hlr same hf.continuousOn

/-- Nonnegative continuous energy with zero integral vanishes up to every face. -/
theorem cell_zero_of_integral_zero (hw : ∀ i, lo i < up i)
    (hf : ContinuousOn f (Icc lo up)) (hn : ∀ z ∈ Icc lo up, 0 ≤ f z)
    (hi : (∫ z, f z.val ∂Cell.cellVolume lo up) = 0) :
    ∀ z ∈ Icc lo up, f z = 0 := by
  unfold Cell.cellVolume at hi
  rw [integral_subtype_comap measurableSet_Icc f] at hi
  have pos : 0 ≤ᵐ[volume.restrict (Icc lo up)] f :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz => hn z hz
  have ae := (integral_eq_zero_iff_of_nonneg_ae pos
    (hf.integrableOn_compact isCompact_Icc)).mp hi
  have hm : (interior (Icc lo up)).Nonempty := by
    refine ⟨fun i => (lo i + up i)/2, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact pi_Icc_mem_nhds' (fun i => by linarith only [hw i]) (fun i => by linarith only [hw i])
  have hs : Icc lo up ⊆ closure (interior (Icc lo up)) := by
    rw [(convex_Icc (𝕜 := ℝ) lo up).closure_interior_eq_closure_of_nonempty_interior hm]
    exact subset_closure
  intro z hz
  exact Measure.eqOn_of_ae_eq ae hf continuousOn_const hs hz

end
end Cusp.Reg

/-!
# Uniform spatial embedding for expanding boxes

Fix an inner box with positive side lengths. Every point in a larger
box lies in a translate of the inner box contained in the larger one.
This gives the same constant on every such box, including its boundary.
-/
namespace Cusp.Reg
open Strip Set MeasureTheory Chain Entry
open scoped ContDiff

variable {n : ℕ} {lo up l r : Point n}

theorem cone_subcell (h : ∀ i, lo i < up i) (hl : l ≤ lo) (hr : up ≤ r)
    (z : Icc l r) :
    ∃ p : Point n, (fun x => p + x) '' Icc lo up ⊆ Icc l r ∧
      ∃ y : Icc lo up, p + y.val = z.val := by
  let p : Point n := fun i => min (z.val i - lo i) (r i - up i)
  have hlp (i) : l i ≤ p i + lo i := by
    apply sub_le_iff_le_add.mp
    exact le_min (sub_le_sub_right (z.property.1 i) _)
      (le_trans (sub_nonpos.mpr (hl i)) (sub_nonneg.mpr (hr i)))
  have hpr (i) : p i + up i ≤ r i :=
    le_sub_iff_add_le.mp (min_le_right _ _)
  have hy : z.val - p ∈ Icc lo up := by
    constructor
    · intro i
      exact le_sub_comm.mp (show p i ≤ z.val i - lo i from min_le_left _ _)
    · intro i
      apply sub_le_comm.mp
      exact le_min (sub_le_sub_left (h i).le _) (sub_le_sub_right (z.property.2 i) _)
  refine ⟨p,?_,⟨_,hy⟩,add_sub_cancel _ _⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i => (hlp i).trans (add_le_add_left (hx.1 i) _),
    fun i => (add_le_add_left (hx.2 i) _).trans (hpr i)⟩

theorem cone_translate_le {p : Point n} {G : Point n → ℝ} (hc : Continuous G)
    (hn : ∀ x, 0 ≤ G x) (hsub : (fun x => p + x) '' Icc lo up ⊆ Icc l r) :
    (∫ y, G (p + y.val) ∂Cell.cellVolume lo up) ≤
      ∫ y, G y.val ∂Cell.cellVolume l r := by
  have tr := (measurePreserving_add_left volume p).setIntegral_image_emb
    (MeasurableEquiv.addLeft p).measurableEmbedding G (Icc lo up)
  unfold Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc (fun y => G (p + y)),
    integral_subtype_comap measurableSet_Icc G, ← tr]
  exact setIntegral_mono_set hc.integrableOn_Icc (ae_of_all _ hn) hsub.eventuallyLE

variable {D : Type*} {κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [DecidableEq κ] [Fintype κ] {K N : ℕ}

theorem cone_low_uniform (h : ∀ i, lo i < up i) (L : Point n →L[ℝ] D)
    (e : κ → D) (t : κ) (σ : Fin (n+1) → κ)
    (hσ : ∀ j, σ j ≠ t) (hL : ∀ j, L (Pi.single j 1) = e (σ j))
    (hN : K + Weights.sob (n+1) ≤ N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (l r : Point n), l ≤ lo → up ≤ r →
    ∀ (o : D) (u v : D → E), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ z : Icc l r,
      ‖mixed e α u (o + L z.val) - mixed e α v (o + L z.val)‖ ≤ A *
        Real.sqrt (∫ y, Entry.spatialDensity e t N u v (o + L y.val) ∂Cell.cellVolume l r) := by
  obtain ⟨A,hA,embed⟩ := low_uniform (E := E) h L e t σ hσ hL hN
  refine ⟨A,hA,?_⟩
  intro l r hl hr o u v hu hv α ha ht z
  obtain ⟨p,hp,y,hy⟩ := cone_subcell h hl hr z
  let G := fun x => spatialDensity e t N u v (o + L x)
  have hc : Continuous G := (spatial_cont e t N hu hv).comp (continuous_const.add L.continuous)
  have bound := cone_translate_le hc (fun x => spatialDensity_nonneg _ _ _ _ _ _) hp
  have est := embed (o + L p) u v hu hv α ha ht y
  rw [add_assoc, ← map_add, hy] at est
  refine est.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hA)
  simpa only [G,map_add,add_assoc] using bound

end Cusp.Reg

/-!
# Continuity of mass on a moving box

At a fixed time almost every point either lies strictly inside every
coordinate interval or stays outside the box. Nearby integrands have
a common bound supported on a fixed compact rectangle.
-/
namespace Cusp.Reg
open Strip Set MeasureTheory Filter
open scoped Topology ContDiff

variable {n : ℕ} {l r : ℝ → Point n} {f : ℝ → Point n → ℝ}

theorem cone_indicator_cont (hl : Continuous l) (hr : Continuous r)
    (hf : Continuous (Function.uncurry f)) (s : ℝ) :
    ∀ᵐ z ∂(volume : Measure (Point n)),
      ContinuousAt (fun t => (Icc (l t) (r t)).indicator (f t) z) s := by
  have ha : (Set.pi univ fun i => Ioo (l s i) (r s i)) =ᵐ[volume] Icc (l s) (r s) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  filter_upwards [ha] with z hz
  by_cases h : z ∈ Icc (l s) (r s)
  · have interior : z ∈ Set.pi univ (fun i => Ioo (l s i) (r s i)) := Eq.mpr hz h
    have hs : ∀ᶠ t in 𝓝 s, ∀ i, l t i ≤ z i ∧ z i ≤ r t i := by
      refine eventually_all.mpr fun i => ?_
      have a := interior i (mem_univ i)
      filter_upwards [((continuous_apply i).comp hl).tendsto s |>.eventually (gt_mem_nhds a.1),
        ((continuous_apply i).comp hr).tendsto s |>.eventually (lt_mem_nhds a.2)] with t h₁ h₂
      exact ⟨le_of_lt h₁,le_of_lt h₂⟩
    have hc : Continuous (fun t => f t z) := hf.comp (continuous_id.prodMk continuous_const)
    refine hc.continuousAt.congr ?_
    filter_upwards [hs] with t ht
    exact (indicator_of_mem (show z ∈ Icc (l t) (r t) from
      ⟨fun i => (ht i).1,fun i => (ht i).2⟩) (f t)).symm
  · have closed : IsClosed {t | z ∈ Icc (l t) (r t)} :=
      (isClosed_le hl continuous_const).inter (isClosed_le continuous_const hr)
    have hs : ∀ᶠ t in 𝓝 s, z ∉ Icc (l t) (r t) := closed.isOpen_compl.mem_nhds h
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hs] with t ht
    exact (indicator_of_not_mem ht (f t)).symm

theorem cone_integral_cont (hl : Continuous l) (hr : Continuous r)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun s => ∫ y, f s y.val ∂Cell.cellVolume (l s) (r s)) := by
  let F := fun t => (Icc (l t) (r t)).indicator (f t)
  have eq (t : ℝ) :
      (∫ y, f t y.val ∂Cell.cellVolume (l t) (r t)) = ∫ z, F t z := by
    unfold Cell.cellVolume F
    rw [integral_subtype_comap measurableSet_Icc (f t), integral_indicator measurableSet_Icc]
  simp_rw [eq]
  refine continuous_iff_continuousAt.mpr fun s => ?_
  let T := Icc (s - 1) (s + 1)
  let B := Icc (l s - 1) (r s + 1)
  have hB : IsCompact B := isCompact_Icc
  have hT : IsCompact T := isCompact_Icc
  obtain ⟨M,hM⟩ := (hT.prod hB).exists_bound_of_continuousOn hf.continuousOn
  let bound := B.indicator (fun _ => max 0 M)
  have int : Integrable bound (volume : Measure (Point n)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const.mpr (Or.inr hB.measure_lt_top))
  refine continuousAt_of_dominated (F := F) ?_ ?_ int (cone_indicator_cont hl hr hf s)
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
    exact hc.aestronglyMeasurable.indicator measurableSet_Icc
  · have near (a : ℝ → Point n) (ha : Continuous a) :
        ∀ᶠ t in 𝓝 s, a t ∈ Icc (a s - 1) (a s + 1) := by
      refine (ha.tendsto s).eventually (pi_Icc_mem_nhds' ?_ ?_)
      · intro i
        simp
      · intro i
        simp
    have time : ∀ᶠ t in 𝓝 s, t ∈ T := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [near l hl,near r hr,time] with t h₁ h₂ ht
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ Icc (l t) (r t)
    · have hb : z ∈ B := ⟨h₁.1.trans hz.1,hz.2.trans h₂.2⟩
      unfold F bound
      rw [indicator_of_mem hz,indicator_of_mem hb]
      exact (hM (t,z) ⟨ht,hb⟩).trans (le_max_right 0 M)
    · unfold F bound
      rw [indicator_of_not_mem hz,norm_zero]
      exact indicator_nonneg (fun _ _ => le_max_left 0 M) z

end Cusp.Reg
