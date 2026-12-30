import MHDFourCusp.GraphSobolev

/-!
# Extending estimates from one transverse cell

Translation by an integral period preserves the graph pointwise
in its two remaining coordinates. This gives both the global
smoothness used in the embedding and the pointwise estimates
on the periodic lift.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open Divergence (Field)
open scoped ContDiff

def displacement (n : Fin 2 → ℤ) : Point :=
  n 0 • ((2*Real.pi) • vec (.y 0)) + n 1 • ((2*Real.pi) • vec (.y 1))

def translate (n : Fin 2 → ℤ) (z : Space) : Space :=
  Fin.cases (z 0) (fun i => z i.succ - n i • (2*Real.pi))

theorem to_cell (z : Space) : ∃ n, translate n z ∈ cylinder := by
  choose n h using fun i : Fin 2 =>
    (existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*Real.pi) (z i.succ) 0).exists
  refine ⟨n,fun i => ?_⟩
  simpa [translate] using Ico_subset_Icc_self (h i)

theorem moved (n : Fin 2 → ℤ) (R : ℝ → ℝ) (s : ℝ) (z : Space) :
    push R (event s (translate n z)) = push R (event s z) - displacement n := by
  rw [push_event,push_event,show translate n z 0 = z 0 by simp [translate]]
  ext i
  cases i with
  | none => simp [event,displacement,Cartesian.spatial,vec,Cartesian.e]
  | some i =>
    fin_cases i <;> simp [event,displacement,Cartesian.spatial,vec,Cartesian.e,
      Pi.single_apply,translate]
    · change z 1 - (n 0 : ℝ) * _ = _
      ring
    · change z 2 - (n 1 : ℝ) * _ = _
      ring

variable {U : Field} {s : ℝ} {R : ℝ → ℝ}

theorem periodic.move (h : periodic U) (n : Fin 2 → ℤ) (x : Point) :
    U (x-displacement n) = U x :=
  (((h 0).zsmul (n 0)).add_period ((h 1).zsmul (n 1))).sub_eq x

theorem periodic.smooth (h : periodic U)
    (hs : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ U (push R (event s z))) (z : Space) :
    ContDiffAt ℝ ∞ U (push R (event s z)) := by
  obtain ⟨n,hn⟩ := to_cell z
  have ht := hs _ hn
  rw [moved] at ht
  have he : U ∘ (fun x => x-displacement n) = U := funext (h.move n)
  have hc := ht.comp (f := fun x => x-displacement n) (push R (event s z))
    (contDiffAt_id.sub contDiffAt_const)
  rwa [he] at hc

theorem periodic.uniform (h : periodic U) {A : ℝ}
    (hs : ∀ z ∈ cylinder, ‖U (push R (event s z))‖^2 ≤ A) (z : Space) :
    ‖U (push R (event s z))‖^2 ≤ A := by
  obtain ⟨n,hn⟩ := to_cell z
  have ht := hs _ hn
  rwa [moved,h.move] at ht

end MHDFourCusp.MHD.CartesianEnergy
end
