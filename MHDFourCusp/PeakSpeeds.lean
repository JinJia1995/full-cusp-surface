import MHDFourCusp.FieldApplication

/-!
# The two positive speeds and the equal compression weights at the critical field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def Hc := Hf b₀
def τ₀ := 1/(Bump.m * Hc)
def μ (i : Family) := if i.branch = 1 then fast b₀ else slow b₀
def a₀ (i : Family) := i.sign * q

theorem Hc_pos : 0 < Hc := Hf_pos critical_mem
theorem τ₀_pos : 0 < τ₀ := bump.time_positive

theorem weight_eq (i : Family) : SingleBump.weight b₀ i = Hc := by
  rcases i.branch_cases with f|s
  · exact weight_fast _ f
  rw [weight_slow _ s]
  have h := critical_time bump
  rw [commonTime,one_div,one_div,inv_inj] at h
  exact mul_left_cancel₀ bump.amplitude.ne' h

theorem μ_fast {i : Family} (h : i.branch = 1) : μ i = fast b₀ := if_pos h

theorem μ_slow {i : Family} (h : i.branch = -1) : μ i = slow b₀ :=
  if_neg (by rw [h]; norm_num)

theorem μ_pos (i : Family) : 0 < μ i := by
  unfold μ
  split
  · exact fast_pos critical_mem
  exact slow_pos critical_mem

theorem speed (i : Family) : c b₀ i = i.sign * μ i := by
  rcases i.branch_cases with f|s
  · rw [μ_fast f,fast_c critical_mem f]
  · rw [μ_slow s,slow_c critical_mem s]

theorem speed_ratio : 11/10 * slow b₀ < fast b₀ := by
  linarith only [narrow_fast.1,narrow_slow.2]

theorem speed_gap : 0 < fast b₀ - slow b₀ := by
  linarith only [narrow_fast.1,narrow_slow.2]

theorem origin (i : Family) : arrival b₀ (pulse ψ) i = τ₀ := by
  rw [arrival,bump.rate_eq critical_mem,weight_eq]
  rfl

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Hc_pos
#print axioms MHDFourCusp.MHD.General.OnePeak.τ₀_pos
#print axioms MHDFourCusp.MHD.General.OnePeak.weight_eq
#print axioms MHDFourCusp.MHD.General.OnePeak.μ_fast
#print axioms MHDFourCusp.MHD.General.OnePeak.μ_slow
#print axioms MHDFourCusp.MHD.General.OnePeak.μ_pos
#print axioms MHDFourCusp.MHD.General.OnePeak.speed
#print axioms MHDFourCusp.MHD.General.OnePeak.speed_ratio
#print axioms MHDFourCusp.MHD.General.OnePeak.speed_gap
#print axioms MHDFourCusp.MHD.General.OnePeak.origin
