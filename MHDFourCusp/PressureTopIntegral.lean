import MHDFourCusp.PressureClockIntegral
import MHDFourCusp.PressureTopWeight

/-!
# Top pressure energy and its spacetime integral

The only integrand on the right consists of the mixed product,
the two differentiated sources and the normal collar flux. All
coefficients in the threshold are fixed before the order N. The
spacetime term has the same unmodified state norm as the density.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open StripNorm (topWords topPower mem_topWords)

def damping (b : Box) (q : Chart) (N : ℕ) (c₀ t : ℝ) :=
  (2*c₀ / μ b q t) * total b q N t

def budget (b : Box) (q : Chart) (N : ℕ) (c₀ : ℝ) :=
  total b q N b.stop + ∫ t in b.start..b.stop, damping b q N c₀ t

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ C K B ε : ℝ}
  {N : ℕ}

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem damping_cont (N : ℕ) : ContinuousOn (damping b q N c₀) (Icc b.start b.stop) :=
  (continuousOn_const.div h.clock.cont fun t ht => (h.clock.pos t ht).ne').mul (h.total_cont N)

theorem damping_nonneg (N : ℕ) {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    0 ≤ damping b q N c₀ t :=
  mul_nonneg (div_nonneg (mul_nonneg (by norm_num) h.rate.le) (h.clock.pos t ht).le)
    (h.total_nonneg ht N)

theorem integral (g : Controlled q.e u r R D C) (hc : 0 ≤ C) (hN : Large N C c₀) :
    budget b q N c₀ ≤ total b q N b.start + ∫ t in b.start..b.stop, costs b q N t := by
  have hv := h.costs_cont N
  have hw := h.damping_cont N
  have he := integrate_right b.time (h.total_cont N) (hv.sub hw)
    (fun t ht => by
      obtain ⟨v,hv,hle⟩ := h.absorption g hc hN ht
      exact ⟨v,hv,le_sub_iff_add_le.mpr hle⟩)
  have hv' : ContinuousOn (costs b q N) (uIcc b.start b.stop) := by
    rw [uIcc_of_le b.time]; exact hv
  have hw' : ContinuousOn (damping b q N c₀) (uIcc b.start b.stop) := by
    rw [uIcc_of_le b.time]; exact hw
  rw [intervalIntegral.integral_sub hv'.intervalIntegrable hw'.intervalIntegrable] at he
  unfold budget
  linarith only [he]

/-- A conditional comparison with the remaining integrable source.
There are no assumptions on derivatives of the energy or on the
spacing minimum. Both have already been computed from the solution. -/
theorem uniform (g : Controlled q.e u r R D C) (hc : 0 ≤ C) (hN : Large N C c₀)
    (hk : 0 ≤ K) (hi : total b q N b.start ≤ B * ε^2)
    (hs : ∀ t ∈ Ico b.start b.stop, costs b q N t ≤
      K * μ b q t ^ (-(9:ℝ)/10) * (total b q N t + ε^2)) :
    budget b q N c₀ + ε^2 ≤ Real.exp (10*K/c₀) * (B+1) * ε^2 := by
  refine Dissipation.accumulate h.clock hk (h.total_cont N) (fun _ ht => h.total_nonneg ht N)
    (h.damping_cont N) (fun _ ht => h.damping_nonneg N ht) hi ?_
  intro t ht
  obtain ⟨v,hv,he⟩ := h.absorption g hc hN ht
  exact ⟨v,hv,he.trans (hs t ht)⟩

end Tube

/-- The order may be fixed before choosing the pressure solution, the
periods, the time interval or the positive minimum spacing. -/
theorem pressure_estimate (i : Family) (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : Eigen, e.Magnetosonic i u d ∧ ∃ r > (0:ℝ), ∀ R D c₀ : ℝ, 0 ≤ D →
      ∃ n : ℕ, ∀ N ≥ n, ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ),
      q.e = e → Tube b q cut u r R D c₀ →
        budget b q N c₀ ≤ total b q N b.start + ∫ t in b.start..b.stop, costs b q N t := by
  obtain ⟨e,hb,r,hr,hg⟩ := branches i hu hd
  refine ⟨e,hb,r,hr,?_⟩
  intro R D c₀ hD
  obtain ⟨C,hC,g⟩ := hg R D hD
  obtain ⟨n,hn⟩ := threshold C c₀
  refine ⟨n,?_⟩
  intro N hN q b cut he h
  subst e
  exact h.integral g hC.le (hn N hN)

end MHDFourCusp.MHD.PressureWord.Top
end
