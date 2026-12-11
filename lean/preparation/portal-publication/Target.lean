import Mathlib

open scoped BigOperators Topology Matrix

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d → 4 ∣ d →
    let coin : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ =>
      !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ]
    let step : ℝ → (ZMod d → Fin 2 × Fin 2 → ℂ) → ZMod d → Fin 2 × Fin 2 → ℂ :=
      fun φ ψ n c =>
        let θ := if c.2 = 0 then Real.pi / 4 else Real.pi * (1 + φ) / 4
        let predecessor := n + (if c.1 = 0 then 1 else -1)
        ∑ b : Fin 2, (coin θ c.1 b : ℂ) * ψ predecessor (c.2, b)
    let initial : ZMod d → Fin 2 × Fin 2 → ℂ := fun n c =>
      if n = 0 ∧ c = (0, 0) then 1 else 0
    let probability : ℝ → ZMod d → ℕ → ℝ := fun φ n t =>
      ∑ c : Fin 2 × Fin 2, Complex.normSq (((step φ)^[t]) initial n c)
    let average : ℝ → ZMod d → ℕ → ℝ := fun φ n T =>
      (∑ t ∈ Finset.range T, probability φ n (t + 1)) / (T : ℝ)
    ∀ n : ZMod d, ∃ limit : ℝ,
      Filter.Tendsto (average 0 n) Filter.atTop (nhds limit) ∧
      Filter.Tendsto (average 2 n) Filter.atTop (nhds limit)
