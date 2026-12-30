import MHDFourCusp.SmallRecovery
import MHDFourCusp.SmallLocal
import MHDFourCusp.SmallChangeUniform
import MHDFourCusp.SmallFrozen
import MHDFourCusp.SmallDefect

/-!
# The coefficient of the energy of the same word

For the three columns a common bound C ε √(H e) gives a square at most
3 H² C² ε² e in the state metric. The final constant uses the unscaled
normal gap and the low derivatives. It is independent of the word.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallCoefficient
open Cusp Top Set
open PressureRows (Chart Eigen)
variable {q : Chart} {x : Point} {e : Eigen} {K W : Set Q} {ε M H C D : ℝ}

theorem local_square (g : StripNorm.UniformTest (symbols e) form K M H)
    (h : Smooth q x) (hk : state q x ∈ K) (α : Word)
    (hz : ‖localZ q α x‖ ≤ C * ε * radius q α x H)
    (hb : ∀ i, ‖localB q α x i‖ ≤ C * ε * radius q α x H) :
    Coupling.square (A q x) (localZ q α x) (localB q α x) ≤
      (2*H*C*ε)^2 * normSq q α x := by
  have hh := zero_le_one.trans g.metric
  have hn := h.norm_nonneg α
  let p := C * ε * radius q α x H
  have hs (v : State) (hv : ‖v‖ ≤ p) : A q x v v ≤ H*p^2 :=
    (g.form _ hk v).forward.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (_root_.norm_nonneg _) hv 2) hh)
  rw [Coupling.square,Fin.sum_univ_two]
  refine (add_le_add (hs _ hz) (add_le_add (hs _ (hb 0)) (hs _ (hb 1)))).trans ?_
  calc
    _ ≤ 4*(H*p^2) := by linarith only [mul_nonneg hh (sq_nonneg p)]
    _ = _ := by
      unfold p radius
      rw [mul_pow (C*ε), Real.sq_sqrt (mul_nonneg hh hn)]
      ring

/-- One coefficient for all scaled branches of this eigenpair on K. -/
theorem uniform (reg : NormalRows.Region (symbols e) K W)
    (dom : ∀ z ∈ K, z.1 ∈ Ω) (g : StripNorm.UniformTest (symbols e) form K M H)
    (hD : 1 ≤ D) :
    ∃ U > (0:ℝ), ∀ {q : Chart} {x : Point} {ε : ℝ},
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → Smooth q x → state q x ∈ K →
      q.J x ≤ 1 → Low q x ε D → ∀ {α : Word}, 2 ≤ α.length →
        |coefficient q α x| ≤ U * ε * normSq q α x := by
  obtain ⟨P,hP,hp⟩ := SmallChange.uniform reg hD
  obtain ⟨F,hF,hf⟩ := SmallFrozen.uniform reg.compact g.regular hD
  obtain ⟨R,hR,hr⟩ := SmallDefect.bound g reg.compact dom D P
  obtain ⟨T,hT,ht⟩ := SmallLocal.bounds P (recoveryCost M P) F hP (recoveryCost_nonneg _ _) hF
  have hH := zero_lt_one.trans_le g.metric
  have hT' := zero_lt_one.trans_le hT
  have hR' := zero_lt_one.trans_le hR
  refine ⟨2*(2*H*T)+R,by positivity,?_⟩
  intro q x ε he he' hs h hk hj low α hn
  have a := hp he he' hs h hk hj low
  have b := hf he he' hs hk low
  obtain ⟨hv,hw⟩ := recover g he he' hs h hk hj a α
  obtain ⟨hz,hy⟩ := ht he he' h hj a b α (radius q α x H)
    (radius_nonneg _ _ _ _) (radius_bounds g hk α).2 hv hw
  have hp' := h.coefficient_bound hn (show 0 < 2*H*T*ε by positivity)
    (local_square g h hk α hz hy) (hr h hk a hj low.physical he he' α)
  rwa [add_mul (2*(2*H*T)) R ε, mul_assoc 2 (2*H*T) ε]

end MHDFourCusp.MHD.PressureWord.SmallCoefficient
end
