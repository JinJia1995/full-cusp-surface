import MHDFourCusp.PeakJetSupport

/-!
# Low velocity implies small jets without assuming a uniform modulus
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {D δ : ℝ}

theorem SmoothFamily.small_at_zero (h : SmoothFamily V D) (n : ℕ) (hd : 0 < δ)
    (s : I) (hs : V s = 0) : ∀ᶠ t in 𝓝 s, Small n δ (V t) := by
  suffices a : ∀ᶠ t in 𝓝 s, ∀ k : Fin (n+1), ∀ x, |iteratedDeriv k.val (V t) x| < δ from
    a.mono fun _ ht k hk => ht ⟨k,Nat.lt_succ_of_le hk⟩
  refine eventually_all.mpr fun k => ?_
  have e (l : ℕ) : iteratedDeriv l (V s) = 0 := by
    induction l with
    | zero => rw [iteratedDeriv_zero,hs]
    | succ l ih => rw [iteratedDeriv_succ,ih]; simp
  obtain ⟨u,w,op,_,sub,inc,ok⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := s)) (isCompact_Icc (a := -D) (b := D))
      (isOpen_lt (h.jets k.val).abs (continuous_const (y := δ))) (by
        rintro ⟨t,x⟩ ⟨ht,_⟩
        change t = s at ht
        change |iteratedDeriv k.val (V t) x| < δ
        rw [ht,e,Pi.zero_apply,abs_zero]
        exact hd)
  filter_upwards [op.mem_nhds (sub (mem_singleton s))] with t ht x
  rcases lt_or_ge D |x| with hx|hx
  · rw [h.jet_off t k.val x hx,abs_zero]; exact hd
  exact ok (a := (t,x)) ⟨ht,inc (abs_le.mp hx)⟩

theorem SmoothFamily.small [CompactSpace I] (h : SmoothFamily V D) (n : ℕ) (hd : 0 < δ) :
    ∃ a > (0:ℝ), ∀ s, (∀ x, |V s x| ≤ a) → Small n δ (V s) :=
  uniform_zero h.eval (h.small_at_zero n hd)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.small_at_zero
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.small
