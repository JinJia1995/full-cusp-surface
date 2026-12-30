import MHDFourCusp.HighCollarEntrance
import MHDFourCusp.HighCollarBuffer

/-! The exterior condition is derived from the actual label
comparison. One uniform constant works for all spatial derivatives
through any prescribed finite order. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open MHD.CartesianEnergy (spaceJet Word)
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

theorem exterior_spacing_actual (c : Σ₀) {δ : ℝ} (hd : 0 < δ) (hl : δ/4 ≤ |c.l|) :
    lo i*δ^2/48 ≤ c.w.J c.v := by
  have hlabel := c.g.old c.time c.hl.le c.y
  have h := label_compare c.h.threshold c.time (hlabel.2.2.trans (c.h.threshold.error (by have := c.gain; omega) i))
  have hr := c.hg.compare (c.g.incoming _ c.time) hlabel.1.le
  have hsq : (δ/4)^2 ≤ c.l^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ δ/4) hl 2
  have hs := mul_nonneg c.pos.le (sub_nonneg.mpr c.interior_time.2.le)
  have hh : lo i * (c.ε*(c.τ i-c.s)+c.l^2) ≤ lo i * (3*(c.ε*(c.τ i-c.s)+c.b^2)) :=
    mul_le_mul_of_nonneg_left h.1 (lo_pos i).le
  dsimp only [Sample.v,Sample.b] at hh ⊢
  linarith only [hr.1,hh,mul_le_mul_of_nonneg_left hsq (lo_pos i).le,mul_nonneg (lo_pos i).le hs]

variable {j : ℝ}
local notation "Σₑ" => Exterior (i := i) (ρ := ρ) (L := L) (B := B) j
local notation "fₑ" => comap (Subtype.val : Σₑ → Σ₀) 𝓕

theorem exterior_actual_all (hj : 0 < j) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ e : Σₑ in fₑ, n+3 ≤ e.val.N →
      ∀ k ≤ n, ∀ α : Word k, ‖spaceJet α (scaledActual e.val) e.val.z‖ ≤ C := by
  classical
  let I := Σ k : Fin (n+1), Word k.val
  have h (a : I) := exterior_actual (ρ := ρ) (L := L) (B := B) (i := i) hj a.2
  choose C hp hC using h
  let C₀ := 1 + ∑ a : I, C a
  have hpos : 0 < C₀ := by
    unfold C₀
    have := Finset.sum_nonneg (s := Finset.univ) (fun a _ => (hp a).le)
    linarith
  refine ⟨C₀,hpos,?_⟩
  filter_upwards [eventually_all.mpr hC] with e he hN k hk α
  let a : I := ⟨⟨k,by omega⟩,α⟩
  have hle : C a ≤ C₀ := by
    unfold C₀
    exact (Finset.single_le_sum (f := C) (fun b _ => (hp b).le) (Finset.mem_univ a)).trans (by linarith)
  exact (he a (by change k+3 ≤ e.val.N; omega)).trans hle

theorem actual_collar_entrance (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ c : Σ₀, c.ε = ε → δ/4 ≤ |c.l| → n+3 ≤ c.N →
      ∀ k ≤ n, ∀ α : Word k, ‖spaceJet α (scaledActual c) c.z‖ ≤ C := by
  let j := lo i*δ^2/48
  have hj : 0 < j := div_pos (mul_pos (lo_pos i) (pow_pos hd 2)) (by norm_num)
  let S := Exterior (i := i) (ρ := ρ) (L := L) (B := B) j
  obtain ⟨C,hC,h⟩ := exterior_actual_all (ρ := ρ) (L := L) (B := B) (i := i) hj n
  refine ⟨C,hC,?_⟩
  have h' : ∀ᶠ e : S in comap (fun e : S => e.val.ε) (𝓝[>] (0:ℝ)), n+3 ≤ e.val.N →
      ∀ k ≤ n, ∀ α : Word k, ‖spaceJet α (scaledActual e.val) e.val.z‖ ≤ C := by
    simpa only [Sample.incoming,comap_comap] using h
  rw [Filter.eventually_comap] at h'
  filter_upwards [h'] with ε hε c hc hl hN
  let e : S := ⟨c,exterior_spacing_actual c hd hl⟩
  exact hε e hc hN

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Dilation.actual_collar_entrance
