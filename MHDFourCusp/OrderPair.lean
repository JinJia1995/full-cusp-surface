import MHDFourCusp.OrderMixture

/-!
# A single acoustic pair for each prescription
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)

theorem acoustic_split (P V : ℝ) :
    acoustic P V = P • acoustic 1 0 + V • acoustic 0 1 := by
  ext s
  rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
  rcases s with _|j|j|_
  · change P = P * 1 + V * 0
    ring
  · change (if j = 0 then V else 0) =
      P * (if j = 0 then (0:ℝ) else 0) + V * (if j = 0 then 1 else 0)
    split <;> ring
  all_goals change 0 = P * 0 + V * 0; ring

theorem acoustic_zero : acoustic 0 0 = 0 := by
  rw [acoustic_split,zero_smul,zero_smul,zero_add]

def Layout.P (b : Fixed) (α : Family → ℝ) := l.mix fun i => pressure b i (α i)
def Layout.V (b : Fixed) (α : Family → ℝ) := l.mix fun i => velocity b i (α i)

theorem Layout.pressure_fixed (α β : Family → ℝ) :
    l.P .pressure α = l.P .pressure β := by
  simp [P,pressure,Fixed.dp]

theorem Layout.velocity_fixed (α β : Family → ℝ) :
    l.V .velocity α = l.V .velocity β := by
  simp [V,velocity,Fixed.dv]

variable (b : Fixed) (α : Family → ℝ)

def Layout.profile (x : ℝ) : State := acoustic (l.P b α x) (l.V b α x)

theorem Layout.pair_support :
    tsupport (l.P b α) ∪ tsupport (l.V b α) ⊆ ⋃ i, I i :=
  union_subset (l.mix_support _) (l.mix_support _)

theorem Layout.zero_pair (i : Family) :
    l.P b α (a i) = 0 ∧ l.V b α (a i) = 0 :=
  ⟨l.mix_at_center _ i,l.mix_at_center _ i⟩

theorem Layout.zero_profile (i : Family) : l.profile b α (a i) = 0 := by
  rw [profile,(l.zero_pair b α i).1,(l.zero_pair b α i).2,acoustic_zero]

theorem Layout.plane : PlaneProfile (l.profile b α) := by
  refine ⟨?_,?_,fun x => by simp [profile,acoustic]⟩
  · have e : l.profile b α = fun x =>
        l.P b α x • acoustic 1 0 + l.V b α x • acoustic 0 1 :=
      funext fun _ => acoustic_split _ _
    rw [e]
    exact ((l.mix_smooth _).smul contDiff_const).add
      ((l.mix_smooth _).smul contDiff_const)
  · apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1:ℝ) 1) isCompact_Icc
    intro x hx
    by_cases inside : x ∈ ⋃ i, I i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp inside
      exact Ioo_subset_Icc_self (l.bounded i hi)
    exfalso
    apply hx
    rw [profile,P,V,(l.mix_off _ inside).eq_of_nhds,(l.mix_off _ inside).eq_of_nhds,
      acoustic_zero]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.acoustic_split
#print axioms MHDFourCusp.MHD.General.Prescribed.acoustic_zero
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.pressure_fixed
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.velocity_fixed
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.pair_support
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.zero_pair
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.zero_profile
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.plane
