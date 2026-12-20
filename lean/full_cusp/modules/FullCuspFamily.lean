import FullCuspSolve
import FullCuspStrong
import FullCuspOverlap

/-!
# A common parameter space of physical Cauchy solutions

The first-time theorem is applied to a fixed autonomous system.
Each output includes both the physical solution below its time graph
and the approximations needed for differentiated level estimates.
-/
namespace Cusp.FullClock
open Cartesian Set Strip StripNorm FullCurrent MeasureTheory Filter SimpleWave Branch
open scoped RealInnerProductSpace ContDiff Topology Real
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}

abbrev Setup (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (f : ℝ → E)
    (w : ℝ → ℝ) (x₀ : ℝ) (ℓ : E →L[ℝ] ℝ) :=
  GraphSetup (JA A D (w x₀)) (JD D) (JΩ D B Ω) (FullShear.Aug.lift ∘ f)
    w x₀ (ℓ.comp FullShear.Aug.physical)

/-- Common constants, all chosen before the physical datum. -/
structure FrameData (g : Setup A D B Ω f w x₀ ℓ) (N : ℕ) (center radius τ : ℝ) where
  L : ℝ
  win : Window (w x₀) L (2*Plane.T w x₀) center radius
  d : ℝ
  ρ : ℝ
  Dext : ℝ
  outer : Set (V E)
  H : Set (V E)
  C : ℝ
  pos : 0 < C
  depth : 0 < d
  bound : 0 < ρ
  small : ρ ≤ g.ref.c/50
  comp : IsCompact H
  safe : H ⊆ JΩ D B Ω
  outcomp : IsCompact outer
  outsafe : outer ⊆ JΩ D B Ω

structure Parameter (δ : ℝ) where
  κ : ℝ
  p : FullCover.Slope
  z : Plane
  radius : κ ≤ δ
  slope : ‖p‖ ≤ κ

variable {δ : ℝ}
def Parameter.d (i : Parameter δ) : Plane → ℝ := modes (coeff i.κ i.p i.z)

def flat (hδ : 0 < δ) : Parameter δ := ⟨0,0,0,hδ.le,le_of_eq (norm_zero)⟩

@[simp] theorem flat_d (hδ : 0 < δ) : (flat hδ).d = fun _ => 0 := by
  ext y
  simp [Parameter.d,flat,coeff,modes]

theorem Parameter.rate (i : Parameter δ) (y : Plane) :
    1 + i.d y = FullCover.rate (FullCover.qCos i.κ) FullCover.vSin i.p (y-i.z) :=
  coeff_eq _ _ _ _

theorem Parameter.smooth (i : Parameter δ) : ContDiff ℝ ∞ i.d := modes_contDiff _

theorem Parameter.positive (i : Parameter δ) (h : δ ≤ 1/12) (y : Plane) : 0 < 1 + i.d y := by
  have := (abs_le.mp (modes_bounds i.slope i.z y).1).1
  unfold Parameter.d
  linarith [i.radius]

theorem Parameter.lip (i : Parameter δ) (y z : Plane) :
    i.d y - i.d z ≤ 8*δ*dist y z := by
  let line := fun t : ℝ => z + t • (y-z)
  have dl (t : ℝ) : HasDerivAt line (y-z) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-z)).const_add z
  have dm (t : ℝ) : HasDerivAt (i.d ∘ line) (fderiv ℝ i.d (line t) (y-z)) t :=
    (i.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (dl t)
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope (i.d ∘ line)
    (fun t => fderiv ℝ i.d (line t) (y-z)) zero_lt_one
    ((continuous_iff_continuousAt.mpr fun t => (dm t).continuousAt).continuousOn)
    (fun t _ => dm t)
  have one : line 1 = y := by simp [line]
  have zero : line 0 = z := by simp [line]
  simp only [Function.comp_apply,one,zero,sub_zero,div_one] at ht
  let L := fderiv ℝ i.d (line t)
  have h (j : Fin 2) : |(y-z) j * L (Pi.single j 1)| ≤ dist y z*(4*δ) := by
    rw [abs_mul,dist_eq_norm]
    exact mul_le_mul (norm_le_pi_norm (y-z) j) (((modes_bounds i.slope i.z (line t)).2 j).trans
      (by linarith [i.radius])) (abs_nonneg _) (norm_nonneg _)
  have rep : y-z = (y-z) 0 • (Pi.single (0 : Fin 2) 1 : Plane)
      + (y-z) 1 • (Pi.single (1 : Fin 2) 1 : Plane) := by
    ext j
    fin_cases j <;> simp [Pi.single_apply]
  rw [← ht]
  change L (y-z) ≤ _
  conv_lhs => rw [rep,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith [(abs_le.mp (h 0)).2,(abs_le.mp (h 1)).2]

variable {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}

/-- The error scale used by the native approximation, for the same J and clock. -/
def FrameData.ξ (b : FrameData g N center radius τ) (J : Init E) (i : Parameter δ) :=
  100*(b.C * size N 0 b.win.R (liftedData J b.win.χ i.d))

def FrameData.K (b : FrameData g N center radius τ) := FullShear.Aug.physical '' b.H

theorem FrameData.compact (b : FrameData g N center radius τ) : IsCompact b.K :=
  b.comp.image FullShear.Aug.physical.continuous

theorem FrameData.inside (b : FrameData g N center radius τ) : b.K ⊆ Ω := by
  rintro _ ⟨v,hv,rfl⟩
  exact (b.safe hv).1

structure Cut (b : FrameData g N center radius τ) (J : Init E) (i : Parameter δ) where
  S : ℝ
  F : Space 2 → V E
  cap_time : S ∈ Ico (Plane.T w x₀-τ+τ/2) (Plane.T w x₀+τ)
  err : |S-Plane.T w x₀| ≤ b.C * size N 0 b.win.R (liftedData J b.win.χ i.d)
  source : Native A D (w x₀) f J b.win.χ i.d g.ref.width b.H S F
  physical : Slice A D f J i.d g.ref.width b.K S F
  right : GraphRegular A D i.d S (u F i.d)
  flat_tail : ∀ x, time 2 x ∈ Ico 0 S → b.L < |longitudinal 2 x| →
    ∃ a, (FullShear.Aug.physical ∘ F) =ᶠ[𝓝[{z | time 2 z ∈ Ico 0 S}] x] fun _ => a
  graph : GraphApproximation g per_pos N τ (b.ξ J i) b.ρ b.d b.Dext b.outer S F

variable {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}
def Cut.U (c : Cut b J i) : Space 2 → E := u c.F i.d
def Cut.H (c : Cut b J i) : Plane → ℝ := cap c.S i.d

theorem Cut.top (c : Cut b J i) : Continuous c.H :=
  continuous_const.mul (continuous_const.add i.smooth.continuous)

theorem Cut.lip (c : Cut b J i) (hτ : τ < Plane.T w x₀) (y z : Plane) :
    c.H y - c.H z ≤ (2*Plane.T w x₀ * (8*δ))*dist y z := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans (i.slope.trans i.radius)
  have top : c.S ≤ 2*Plane.T w x₀ := by linarith [c.cap_time.2]
  calc
    _ = c.S * (i.d y - i.d z) := by unfold Cut.H cap;ring
    _ ≤ _ := by
      rw [mul_assoc (2*Plane.T w x₀)]
      exact mul_le_mul_of_nonneg_left (i.lip y z) c.source.positive.le |>.trans
        (mul_le_mul_of_nonneg_right top (by positivity))

theorem Cut.asClassical (c : Cut b J i) : FullAtlas.Overlap.Classical A D b.K c.H c.U := by
  have region : FullAtlas.Overlap.domain c.H = graphRegion i.d c.S := by
    ext x
    change (_ ∧ time 2 x < c.S*(1+i.d _)) ↔ _ ∧ time 2 x < (1+i.d _)*c.S
    rw [mul_comm c.S]
    rfl
  refine ⟨c.top,fun x hx => c.physical.states x hx,?_,fun x hx h => ?_⟩
  · rw [region]
    exact c.right.contDiff
  · exact (c.physical.interior x ⟨h,hx.2⟩).2

theorem Cut.same_trace {j : Parameter δ} (c : Cut b J i) (e : Cut b J j)
    (small : δ ≤ 1/12) (x : Space 2) (hx : time 2 x = 0) : c.U x = e.U x := by
  have cont {k : Parameter δ} (w : Cut b J k) : Continuous (w.U ∘ spatial 2) :=
    w.asClassical.smooth.continuousOn.comp_continuous (spatial 2).continuous fun z =>
      ⟨le_rfl, mul_pos w.source.positive (k.positive small _)⟩
  have ae : c.U ∘ spatial 2 =ᵐ[volume] e.U ∘ spatial 2 :=
    by filter_upwards [c.physical.trace,e.physical.trace] with z hz he using hz.trans he.symm
  have h := ((cont c).ae_eq_iff_eq volume (cont e)).mp ae
  let z : Point 2 := fun j => x (some j)
  have rep : spatial 2 z = x := by ext j; cases j with
    | none => exact hx.symm
    | some j => rfl
  exact rep ▸ congrFun h z

end
end Cusp.FullClock
