import PointwiseCusp
import PlaneCusp

/-!
# Uniform bounds for the physical paths of fixed labels

The plane position is bounded on the fixed time window and its speed
is bounded on the label cell. To compare two graph positions, we first
put both times on the later graph using uniqueness on the common fiber.
The low norm then bounds the change in the deviation from plane motion.
-/
namespace Cusp.SimpleWave.Reference
open Set Frame Normal Strip StripNorm
open scoped ContDiff

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}

set_option maxHeartbeats 1800000 in
theorem uniform_path (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (ax : Axes e t a y θ l lo up ref.r) :
    ∃ B L : ℝ, ∀ {t₀ T Tmax ξ : ℝ} {S : Q ι E → LocalEnergy.Form E}
      {r : D → Q ι E} {U₀ : E}
      {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
      {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax},
      Ico t₀ (min T Tmax) ⊆ Icc (Plane.T w x₀-ref.r) (Plane.T w x₀+ref.r) →
      ξ ≤ 1 → (∀ v, Realizes (h v) (g v)) → SameFibers h →
      (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ),
        (g v).low (n+1) (planePosition l θ ref.ξ (w ∘ ref.ξ)) s ≤ ξ*(ref.c/100)) →
      ∀ z : Icc lo up,
        (∀ v : Ico t₀ (min T Tmax), |(g v).φ (ax.point v z)| ≤ B) ∧
        ∀ v u : Ico t₀ (min T Tmax),
          |(g v).φ (ax.point v z) - (g u).φ (ax.point u z)| ≤ L * |(v : ℝ)-u| := by
  let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
  have hψ : ContDiff ℝ ∞ ψ := planePosition_smooth l θ ref.smooth (wave.speed.comp ref.smooth)
  have box : IsCompact (Icc (Plane.T w x₀-ref.r) (Plane.T w x₀+ref.r) ×ˢ
      (univ : Set (Icc lo up))) := isCompact_Icc.prod isCompact_univ
  obtain ⟨B,pos⟩ := box.exists_bound_of_continuousOn
    (hψ.continuous.comp ax.continuous).continuousOn
  have speed : Continuous (fun z : Icc lo up => (w ∘ ref.ξ) (z.val ax.k)) :=
    (wave.speed.comp ref.smooth).continuous.comp ((continuous_apply ax.k).comp continuous_subtype_val)
  obtain ⟨L,vel⟩ := isCompact_univ.exists_bound_of_continuousOn speed.continuousOn
  refine ⟨ref.c/100+B,ref.c/100+L,?_⟩
  intro t₀ T Tmax ξ S r U₀ h g times small ok same low z
  have error : ξ*(ref.c/100) ≤ ref.c/100 :=
    mul_le_of_le_one_left (div_nonneg ref.positive.le (by norm_num)) small
  constructor
  · intro v
    have bound : |ψ (ax.point v z)| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact pos ((v : ℝ),z) ⟨times v.property,mem_univ _⟩
    have dev := (GraphInterval.position_low ax (g v) hψ (low v v ⟨v.property.1,le_rfl⟩) z).1
    calc
      _ = |(g v).φ (ax.point v z) - ψ (ax.point v z) + ψ (ax.point v z)| := by
        rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (dev.trans error) bound)
  have plane (s : ℝ) :
      ψ (ax.point s z) = ref.ξ (z.val ax.k) + s * (w ∘ ref.ξ) (z.val ax.k) := by
    simp only [ψ,planePosition,(ax.at_point s z).1,(ax.at_point s z).2]
  have bound : |(w ∘ ref.ξ) (z.val ax.k)| ≤ L := by
    simpa only [Real.norm_eq_abs] using vel z (mem_univ _)
  have ordered (v u : Ico t₀ (min T Tmax)) (hu : (u : ℝ) ≤ v) :
      |(g v).φ (ax.point v z) - (g u).φ (ax.point u z)| ≤ (ref.c/100+L)*|(v : ℝ)-u| := by
    have dt := sub_nonneg.mpr hu
    have dev := GraphInterval.position_modulus ax (g v) hψ ⟨u.property.1,hu⟩ (low v) z
    rw [Real.norm_eq_abs,(Realizes.agree ok same v u hu z).1] at dev
    have motion : |ψ (ax.point v z) - ψ (ax.point u z)| ≤ L*((v : ℝ)-u) := by
      rw [plane,plane,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_nonneg dt,mul_comm]
      exact mul_le_mul_of_nonneg_right bound dt
    rw [abs_of_nonneg dt,add_mul]
    rw [show (g v).φ (ax.point v z) - (g u).φ (ax.point u z) =
      ((g v).φ (ax.point v z) - ψ (ax.point v z) -
        ((g u).φ (ax.point u z) - ψ (ax.point u z))) +
        (ψ (ax.point v z) - ψ (ax.point u z)) by ring]
    exact (abs_add_le _ _).trans
      (add_le_add (dev.trans (mul_le_mul_of_nonneg_right error dt)) motion)
  intro v u
  rcases le_total (u : ℝ) (v : ℝ) with hu | hv
  · exact ordered v u hu
  · rw [abs_sub_comm,abs_sub_comm (v : ℝ)]
    exact ordered u v hv

end Cusp.SimpleWave.Reference
