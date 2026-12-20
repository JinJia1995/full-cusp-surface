import FullCuspShear
import FullCuspCurrent

/-!
# Five compactly supported auxiliary variables

Two transport speeds differing by one recover the coefficient τ ∂ᵢd
in a time rescaling. The difference of the transported linear profiles
recovers time in the central region, independently of the physical state.
-/
namespace Cusp.FullClock
open Cartesian Set Strip FullCurrent
open scoped InnerProductSpace ContDiff Topology
noncomputable section

abbrev Channel := Option (Bool × Fin 2)
abbrev W := EuclideanSpace ℝ Channel

def speed (b : ℝ) : Channel → ℝ
  | none => b+1
  | some (false, _) => b+1
  | some (true, _) => b+2

def coord (j : Channel) : W →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Channel => ℝ) j
def vec : (Channel → ℝ) ≃L[ℝ] W :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Channel => ℝ)).symm

def P (b : ℝ) : W →L[ℝ] W :=
  vec.toContinuousLinearMap.comp (ContinuousLinearMap.pi (φ := fun _ => ℝ)
    (fun j => speed b j • coord j))

def dCoeff : W →L[ℝ] ℝ := coord none
def kCoeff : W →L[ℝ] Plane :=
  ContinuousLinearMap.pi (φ := fun _ => ℝ)
    (fun i => coord (some (false,i)) - coord (some (true,i)))

theorem P_apply (b : ℝ) (z : W) (j : Channel) : P b z j = speed b j * z j := rfl

theorem P_symm (b : ℝ) (z w : W) : ⟪P b z,w⟫_ℝ = ⟪z,P b w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [P_apply, P_apply]
  change w i * (speed b i * z i) = speed b i * w i * z i
  ring

theorem P_sep (b : ℝ) (z : W) (hz : P b z = b • z) : z = 0 := by
  apply PiLp.ext
  intro j
  have h := congrArg (fun w : W => w j) hz
  change speed b j * z j = b * z j at h
  change z j = 0
  rcases j with _|⟨_|_,i⟩ <;> simp only [speed] at h <;> linarith

def sonicLine (c : ℝ) : Space 2 := e none + c • e (some 0)

theorem time_line (c : ℝ) : time 2 (sonicLine c) = 1 := by
  simp [sonicLine]

theorem x_line (c : ℝ) : longitudinal 2 (sonicLine c) = c := by
  simp [sonicLine, longitudinal, e, Pi.single_apply]

theorem y_line (c : ℝ) : transverse (sonicLine c) = 0 := by
  simp [sonicLine]

def foot (x : Space 2) (c : ℝ) : Space 2 :=
  x - time 2 x • sonicLine c

@[simp] theorem foot_time (x : Space 2) (c : ℝ) : time 2 (foot x c) = 0 := by
  simp [foot,time_line]

@[simp] theorem foot_long (x : Space 2) (c : ℝ) :
    longitudinal 2 (foot x c) = longitudinal 2 x - time 2 x * c := by
  simp [foot,x_line]

@[simp] theorem foot_trans (x : Space 2) (c : ℝ) : transverse (foot x c) = transverse x := by
  simp [foot,y_line]

variable {S b : ℝ} {Z : Space 2 → W}

/-- For each individual channel the equation gives constancy on its own line.
Only continuity is required at the initial time. -/
theorem solution (hZ : ContinuousOn Z {x | time 2 x ∈ Ico 0 S})
    (htr : ∀ x, time 2 x ∈ Ioo 0 S →
      DifferentiableAt ℝ Z x ∧ FullShear.Aug.transport (P b) Z x)
    {x : Space 2} (hx : time 2 x ∈ Ico 0 S) (j : Channel) :
    Z x j = Z (foot x (speed b j)) j := by
  let c := speed b j
  let line := fun t : ℝ => foot x c + t • sonicLine c
  have ht (t : ℝ) : time 2 (line t) = t := by simp [line,time_line]
  have hline (t : ℝ) : HasDerivAt line (sonicLine c) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (sonicLine c)).const_add (foot x c)
  let F := fun t => coord j (Z (line t))
  have hd : ∀ t ∈ Ioo 0 (time 2 x), HasDerivAt F (0:ℝ) t := by
    intro t h
    obtain ⟨df,eq⟩ := htr (line t) (by rw [ht]; exact ⟨h.1,h.2.trans hx.2⟩)
    have hj := congrArg (coord j) eq
    have val : coord j (fderiv ℝ Z (line t) (sonicLine c)) = 0 := by
      simp only [sonicLine,map_add,map_smul,smul_eq_mul]
      exact hj
    rw [← val]
    exact (coord j).hasFDerivAt.comp_hasDerivAt t
      (df.hasFDerivAt.comp_hasDerivAt t (hline t))
  have hc : ContinuousOn F (Icc 0 (time 2 x)) := by
    apply (coord j).continuous.comp_continuousOn
    apply hZ.comp (show Continuous line from continuous_iff_continuousAt.mpr
      fun t => (hline t).continuousAt).continuousOn
    intro t h
    change time 2 (line t) ∈ Ico 0 S
    rw [ht]
    exact ⟨h.1,h.2.trans_lt hx.2⟩
  have htop : F (time 2 x) = F 0 := by
    rcases hx.1.eq_or_lt with h|h
    · rw [h]
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h hc hd
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne'
  simpa [F,line,foot,c,coord] using htop

def data (χ : ℝ → ℝ) (d : Plane → ℝ) (x : Space 2) : W :=
  vec (fun j => match j with
    | none => χ (longitudinal 2 x) * d (transverse x)
    | some (_,i) => χ (longitudinal 2 x) * longitudinal 2 x *
        fderiv ℝ d (transverse x) (Pi.single i 1))

variable {χ : ℝ → ℝ} {d : Plane → ℝ}

theorem readout (hZ : ContinuousOn Z {x | time 2 x ∈ Ico 0 S})
    (htr : ∀ x, time 2 x ∈ Ioo 0 S →
      DifferentiableAt ℝ Z x ∧ FullShear.Aug.transport (P b) Z x)
    (h₀ : ∀ x, time 2 x = 0 → Z x = data χ d x)
    {x : Space 2} (hx : time 2 x ∈ Ico 0 S)
    (cut : ∀ j, χ (longitudinal 2 x - time 2 x * speed b j) = 1) :
    1 + dCoeff (Z x) = lapse d x ∧ kCoeff (Z x) = slope d x := by
  constructor
  · change 1 + Z x none = 1 + d (transverse x)
    rw [solution hZ htr hx, h₀ _ (foot_time _ _)]
    change 1 + χ (longitudinal 2 (foot x _)) * d (transverse (foot x _)) = _
    rw [foot_long,foot_trans,cut,one_mul]
  · funext i
    change Z x (some (false,i)) - Z x (some (true,i)) = _
    rw [solution hZ htr hx, solution hZ htr hx (some (true,i)), h₀ _ (foot_time _ _),
      h₀ _ (foot_time _ _)]
    let a := foot x (speed b (some (false,i)))
    let r := foot x (speed b (some (true,i)))
    change χ (longitudinal 2 a) * longitudinal 2 a * fderiv ℝ d (transverse a) (Pi.single i 1)
      - χ (longitudinal 2 r) * longitudinal 2 r * fderiv ℝ d (transverse r) (Pi.single i 1) = _
    simp only [a,r,foot_long,foot_trans,cut,one_mul,FullCurrent.slope]
    simp only [speed]
    ring

/-- A uniform pointwise bound propagates component by component on the whole cylinder. -/
theorem bound (hZ : ContinuousOn Z {x | time 2 x ∈ Ico 0 S})
    (htr : ∀ x, time 2 x ∈ Ioo 0 S →
      DifferentiableAt ℝ Z x ∧ FullShear.Aug.transport (P b) Z x)
    {ρ : ℝ} (hp : 0 < ρ)
    (h₀ : ∀ x, time 2 x = 0 → ‖Z x‖ ≤ ρ/3)
    {x : Space 2} (hx : time 2 x ∈ Ico 0 S) : ‖Z x‖ ≤ ρ := by
  have sq : ‖Z x‖ ^ 2 ≤ ∑ _j : Channel, (ρ/3)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro j _
    rw [solution hZ htr hx j]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans (h₀ _ (foot_time _ _))) 2
  have card : Fintype.card Channel = 5 := by decide
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at sq
  norm_num at sq
  nlinarith

end
end Cusp.FullClock
