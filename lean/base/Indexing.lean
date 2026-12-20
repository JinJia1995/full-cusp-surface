import Exchange
import Spatial

/-!
# Weighted estimates uniform over a family of slices

An index in T can encode time, the data and the current regular slab.
All constants are chosen before the slice. Continuous scalar majorants
let us sum finite expansions without a separate measurability argument
for each intermediate expression.
-/
namespace Cusp.Slice
open MeasureTheory Exchange Weights
noncomputable section

structure Family (T Ω : Type*) [TopologicalSpace Ω] where
  μ : T → ℝ
  J : T → Ω → ℝ
  F : T → ℝ
  pos : ∀ s, 0 < μ s
  small : ∀ s, μ s ≤ 1
  cont : ∀ s, Continuous (J s)
  lo : ∀ s z, μ s ≤ J s z
  hi : ∀ s z, J s z ≤ 1
  nonneg : ∀ s, 0 ≤ F s
  boot : ∀ s, F s ≤ 1

variable {T Ω E G : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedAddCommGroup G]
  {m : Measure Ω} {P : Family T Ω} {w : T → ℝ}

def weight (P : Family T Ω) (d : ℕ) (n p : ℕ) (s : T) :=
  ρ (P.μ s) (s₀ d) n p

omit [MeasurableSpace Ω] in
theorem positive (P : Family T Ω) (d n p : ℕ) (s : T) :
    0 < weight P d n p s := Real.rpow_pos_of_pos (P.pos s) _

/-- The constant C is uniform in the entire family, including small μ.
The majorant is allowed to depend on the individual slice. -/
def Control (m : Measure Ω) (P : Family T Ω) (w : T → ℝ) (f : T → Ω → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ∃ g : Ω → ℝ, Continuous g ∧
    (∀ z, ‖f s z‖ ≤ ‖g z‖) ∧ w s * size m (P.J s) g ≤ C * P.F s

variable {f h : T → Ω → E} {g : T → Ω → G}

theorem of_size (cf : ∀ s, Continuous (f s)) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ s, w s * size m (P.J s) (f s) ≤ C * P.F s) :
    Control m P w f := by
  refine ⟨C,hc,fun s => ⟨fun z => ‖f s z‖, (cf s).norm, ?_, ?_⟩⟩
  · intro z
    simp
  · simpa only [size, norm_norm] using bound s

theorem Control.zero (m : Measure Ω) (P : Family T Ω) (w : T → ℝ) :
    Control m P w (fun _ _ => (0 : E)) := by
  refine of_size (fun _ => continuous_const) (C := 0) le_rfl ?_
  intro s
  simp [size]

theorem Control.mono (hg : Control m P w g) (le : ∀ s z, ‖f s z‖ ≤ ‖g s z‖) :
    Control m P w f := by
  obtain ⟨C,hc,H⟩ := hg
  refine ⟨C,hc,?_⟩
  intro s
  obtain ⟨u,hu,hl,hb⟩ := H s
  exact ⟨u,hu,fun z => (le s z).trans (hl z),hb⟩

theorem Control.of_eq (hh : Control m P w h) (he : ∀ s z, f s z = h s z) :
    Control m P w f := hh.mono fun s z => le_of_eq (congrArg norm (he s z))

theorem Control.relax (hf : Control m P w f) {v : T → ℝ} (hw : ∀ s, v s ≤ w s) :
    Control m P v f := by
  obtain ⟨C,hc,H⟩ := hf
  refine ⟨C,hc,?_⟩
  intro s
  obtain ⟨u,hu,hl,hb⟩ := H s
  exact ⟨u,hu,hl,(mul_le_mul_of_nonneg_right (hw s) (Real.sqrt_nonneg _)).trans hb⟩

theorem Control.scale {C : ℝ} (hg : Control m P w g) (hc : 0 ≤ C)
    (le : ∀ s z, ‖f s z‖ ≤ C * ‖g s z‖) :
    Control m P w f := by
  obtain ⟨D,hd,H⟩ := hg
  refine ⟨C*D,mul_nonneg hc hd,?_⟩
  intro s
  obtain ⟨u,hu,hl,hb⟩ := H s
  refine ⟨fun z => C * u z,continuous_const.mul hu,?_,?_⟩
  · intro z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact (le s z).trans (mul_le_mul_of_nonneg_left (hl z) hc)
  · have hs : size m (P.J s) (fun z => C * u z) = C * size m (P.J s) u := by
      have he : (fun z => P.J s z * ‖C*u z‖^2) =
          (fun z => C^2 * (P.J s z * ‖u z‖^2)) := by
        funext z
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, mul_left_comm]
      unfold size
      rw [he, integral_const_mul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hc]
    rw [hs, mul_left_comm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left hb hc

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

theorem int_sq (m : Measure Ω) [IsFiniteMeasure m] {r : Ω → ℝ} {u : Ω → E}
    (hr : Continuous r) (hu : Continuous u) :
    Integrable (fun z => r z * ‖u z‖^2) m :=
  Spatial.integrable_slice m (hr.mul (hu.norm.pow 2))

theorem size_le {r : Ω → ℝ} {u : Ω → E} {v : Ω → G}
    (m : Measure Ω) [IsFiniteMeasure m] (hr : Continuous r) (hp : ∀ z, 0 ≤ r z)
    (hu : Continuous u) (hv : Continuous v) (h : ∀ z, ‖u z‖ ≤ ‖v z‖) :
    size m r u ≤ size m r v :=
  Real.sqrt_le_sqrt (integral_mono (int_sq m hr hu) (int_sq m hr hv)
    fun z => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h z) 2) (hp z))

theorem Control.estimate (hf : Control m P w f) (hw : ∀ s, 0 ≤ w s)
    (cf : ∀ s, Continuous (f s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, w s * size m (P.J s) (f s) ≤ C * P.F s := by
  obtain ⟨C,hc,H⟩ := hf
  refine ⟨C,hc,?_⟩
  intro s
  obtain ⟨u,hu,hl,hb⟩ := H s
  have hsize := size_le m (P.cont s) (fun z => (P.pos s).le.trans (P.lo s z)) (cf s) hu hl
  exact (mul_le_mul_of_nonneg_left hsize (hw s)).trans hb

theorem Control.add (hf : Control m P w f) (hh : Control m P w h) (hw : ∀ s, 0 ≤ w s) :
    Control m P w (fun s z => f s z + h s z) := by
  obtain ⟨C,hc,H⟩ := hf
  obtain ⟨D,hd,K⟩ := hh
  refine ⟨2*(C+D),by positivity,?_⟩
  intro s
  obtain ⟨u,hu,hl,hb⟩ := H s
  obtain ⟨v,hv,hl',hb'⟩ := K s
  let r := fun z => ‖u z‖ + ‖v z‖
  have cr : Continuous r := hu.norm.add hv.norm
  have er (z : Ω) : ‖r z‖ = ‖u z‖ + ‖v z‖ :=
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨r,cr,?_,?_⟩
  · intro z
    rw [er]
    exact (norm_add_le _ _).trans (add_le_add (hl z) (hl' z))
  · have h2 := Exchange.two_terms (L := 1) (g := u) (u := v) (f := r)
      (Filter.Eventually.of_forall fun z => (P.pos s).le.trans (P.lo s z)) zero_le_one
      (Filter.Eventually.of_forall fun z => by rw [er, one_mul])
      (int_sq m (P.cont s) hu) (int_sq m (P.cont s) hv) (int_sq m (P.cont s) cr)
    exact (mul_le_mul_of_nonneg_left h2 (hw s)).trans (by linarith only [hb,hb'])

theorem Control.sum {ι : Type*} (S : Finset ι) (v : ι → T → Ω → E) (hw : ∀ s, 0 ≤ w s)
    (hv : ∀ i ∈ S, Control m P w (v i)) :
    Control m P w (fun s z => ∑ i ∈ S, v i s z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Control.zero m P w
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self i S)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj)) hw

end
end Cusp.Slice
