import Mathlib
import Target

private noncomputable def coin89D4 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ]

private noncomputable def step89D4 (d : ℕ) (φ : ℝ)
    (ψ : ZMod d → Fin 2 × Fin 2 → ℂ) (n : ZMod d) (c : Fin 2 × Fin 2) : ℂ :=
  let θ := if c.2 = 0 then Real.pi / 4 else Real.pi * (1 + φ) / 4
  let predecessor := n + (if c.1 = 0 then 1 else -1)
  ∑ b : Fin 2, (coin89D4 θ c.1 b : ℂ) * ψ predecessor (c.2, b)

private def initial89D4 (d : ℕ) (n : ZMod d) (c : Fin 2 × Fin 2) : ℂ :=
  if n = 0 ∧ c = (0, 0) then 1 else 0

private lemma coin89D4_pi4_mul_transpose :
    ∀ a b : Fin 2,
      ∑ k : Fin 2, (coin89D4 (Real.pi / 4) a k : ℂ) * star (coin89D4 (Real.pi / 4) b k : ℂ) =
        if a = b then 1 else 0 := by
  intro a b
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases a <;> fin_cases b <;>
    simp [coin89D4, Fin.sum_univ_two, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    ring_nf <;>
    simp [hsq]

private lemma coin89D4_three_pi4_eq (c1 b : Fin 2) :
    coin89D4 (Real.pi * (1 + 2) / 4) c1 b =
      (if c1 = b then (-1 : ℝ) else 1) * coin89D4 (Real.pi / 4) c1 b := by
  have hcos : Real.cos (Real.pi * (1 + 2) / 4) = -Real.cos (Real.pi / 4) := by
    have h1 : Real.pi * (1 + 2) / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.cos_pi_sub]
  have hsin : Real.sin (Real.pi * (1 + 2) / 4) = Real.sin (Real.pi / 4) := by
    have h1 : Real.pi * (1 + 2) / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h1, Real.sin_pi_sub]
  fin_cases c1 <;> fin_cases b <;> simp [coin89D4, hcos, hsin]

private def ipowZMod (d : ℕ) [NeZero d] (n : ZMod d) : ℂ :=
  Complex.I ^ n.val

private lemma ipowZMod_add (d : ℕ) [NeZero d] (h4 : 4 ∣ d) (n m : ZMod d) :
    ipowZMod d (n + m) = ipowZMod d n * ipowZMod d m := by
  simp only [ipowZMod, ZMod.val_add, ← pow_add]
  have hmod : ((n.val + m.val) % d) % 4 = (n.val + m.val) % 4 := Nat.mod_mod_of_dvd _ h4
  have hpow : ∀ k : ℕ, (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 4]
    rw [pow_add, pow_mul]
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    rw [hI4, one_pow, one_mul]
  rw [hpow ((n.val + m.val) % d), hpow (n.val + m.val), hmod]

private lemma ipowZMod_one (d : ℕ) [NeZero d] (h4 : 4 ∣ d) :
    ipowZMod d 1 = Complex.I := by
  have hd : 1 < d := by
    have hpos : 0 < d := NeZero.pos d
    obtain ⟨k, rfl⟩ := h4
    omega
  simp only [ipowZMod, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hd, pow_one]

private lemma ipowZMod_neg_one (d : ℕ) [NeZero d] (h4 : 4 ∣ d) :
    ipowZMod d (-1) = -Complex.I := by
  have hmul : ipowZMod d (-1) * ipowZMod d 1 = ipowZMod d 0 := by
    rw [← ipowZMod_add d h4 (-1) 1, neg_add_cancel]
  rw [ipowZMod_one d h4] at hmul
  have h0 : ipowZMod d 0 = 1 := by simp [ipowZMod]
  rw [h0] at hmul
  have h1 : ipowZMod d (-1) * Complex.I * (-Complex.I) = 1 * (-Complex.I) :=
    congrArg (· * (-Complex.I)) hmul
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc ipowZMod d (-1) = ipowZMod d (-1) * (Complex.I * (-Complex.I)) := by rw [hI, mul_one]
    _ = ipowZMod d (-1) * Complex.I * (-Complex.I) := by ring
    _ = 1 * (-Complex.I) := h1
    _ = -Complex.I := one_mul _

private def alpha89D4 (c : Fin 2 × Fin 2) : ℂ :=
  if c.1 = 1 ∧ c.2 = 0 then -1 else 1

private def gauge89D4 (d : ℕ) [NeZero d] (ψ : ZMod d → Fin 2 × Fin 2 → ℂ) :
    ZMod d → Fin 2 × Fin 2 → ℂ :=
  fun n c => ipowZMod d n * alpha89D4 c * ψ n c

private lemma gauge89D4_initial (d : ℕ) [NeZero d] :
    gauge89D4 d (initial89D4 d) = initial89D4 d := by
  funext n c
  simp only [gauge89D4, initial89D4]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp [ipowZMod, alpha89D4]
  · simp

private lemma step89D4_two_gauge (d : ℕ) [NeZero d] (h4 : 4 ∣ d)
    (ψ : ZMod d → Fin 2 × Fin 2 → ℂ) :
    step89D4 d 2 (gauge89D4 d ψ) =
      fun n c => Complex.I * gauge89D4 d (step89D4 d 0 ψ) n c := by
  funext n c
  rcases c with ⟨c1, c2⟩
  simp only [step89D4, gauge89D4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ipowZMod_add d h4]
  fin_cases c1 <;> fin_cases c2 <;> fin_cases b
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ipowZMod_one d h4, ipowZMod_neg_one d h4, alpha89D4,
      coin89D4_three_pi4_eq, and_self, and_false, false_and]
    ring_nf
    try (simp; ring)

private lemma step89D4_two_iterate (d : ℕ) [NeZero d] (h4 : 4 ∣ d) (t : ℕ) :
    (step89D4 d 2)^[t] (initial89D4 d) =
      fun n c => Complex.I ^ t * gauge89D4 d ((step89D4 d 0)^[t] (initial89D4 d)) n c := by
  induction t with
  | zero =>
    simp [gauge89D4_initial]
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hlin : ∀ (α : ℂ) (φ : ZMod d → Fin 2 × Fin 2 → ℂ),
        step89D4 d 2 (fun n c => α * φ n c) = fun n c => α * step89D4 d 2 φ n c := by
      intro α φ
      funext n c
      simp only [step89D4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hlin, step89D4_two_gauge d h4]
    funext n c
    rw [pow_succ']
    ring

private lemma normSq_ipowZMod (d : ℕ) [NeZero d] (n : ZMod d) :
    Complex.normSq (ipowZMod d n) = 1 := by
  simp [ipowZMod, map_pow, Complex.normSq_I]

private lemma normSq_alpha89D4 (c : Fin 2 × Fin 2) :
    Complex.normSq (alpha89D4 c) = 1 := by
  simp only [alpha89D4]
  split_ifs <;> simp

private lemma prob_two_eq_prob_zero (d : ℕ) [NeZero d] (h4 : 4 ∣ d) (n : ZMod d) (t : ℕ) :
    (∑ c : Fin 2 × Fin 2, Complex.normSq (((step89D4 d 2)^[t]) (initial89D4 d) n c)) =
      ∑ c : Fin 2 × Fin 2, Complex.normSq (((step89D4 d 0)^[t]) (initial89D4 d) n c) := by
  rw [step89D4_two_iterate d h4 t]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [gauge89D4, map_mul, map_pow, Complex.normSq_I, one_pow, one_mul,
    normSq_ipowZMod, normSq_alpha89D4]

private noncomputable def stepMat89D4 (d : ℕ) [NeZero d] :
    Matrix (ZMod d × Fin 2 × Fin 2) (ZMod d × Fin 2 × Fin 2) ℂ :=
  fun p q =>
    if q.1 = p.1 + (if p.2.1 = 0 then 1 else -1) ∧ q.2.1 = p.2.2 then
      (coin89D4 (Real.pi / 4) p.2.1 q.2.2 : ℂ)
    else 0

private lemma stepMat89D4_mulVec (d : ℕ) [NeZero d] (ψ : ZMod d → Fin 2 × Fin 2 → ℂ)
    (n : ZMod d) (c : Fin 2 × Fin 2) :
    (Matrix.mulVec (stepMat89D4 d) (fun p : ZMod d × Fin 2 × Fin 2 => ψ p.1 p.2)) (n, c) =
      step89D4 d 0 ψ n c := by
  simp only [Matrix.mulVec, dotProduct, stepMat89D4, step89D4, Fintype.sum_prod_type]
  have h1 :
      ∑ m : ZMod d, ∑ d1 : Fin 2, ∑ d2 : Fin 2,
        (if m = n + (if c.1 = 0 then 1 else -1) ∧ d1 = c.2 then
          (coin89D4 (Real.pi / 4) c.1 d2 : ℂ)
        else 0) * ψ m (d1, d2) =
      ∑ d2 : Fin 2, (coin89D4 (Real.pi / 4) c.1 d2 : ℂ) *
        ψ (n + (if c.1 = 0 then 1 else -1)) (c.2, d2) := by
    rw [Finset.sum_eq_single (n + (if c.1 = 0 then 1 else -1))]
    · rw [Finset.sum_eq_single c.2]
      · refine Finset.sum_congr rfl fun d2 _ => by simp
      · intro d1 _ hd1
        refine Finset.sum_eq_zero fun d2 _ => by simp [hd1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro m _ hm
      refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun d2 _ => by simp [hm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1]
  split_ifs <;> simp

private lemma stepMat89D4_mul_conjTranspose (d : ℕ) [NeZero d] :
    stepMat89D4 d * (stepMat89D4 d).conjTranspose = 1 := by
  ext ⟨n, c1, c2⟩ ⟨n', c1', c2'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, stepMat89D4,
    Fintype.sum_prod_type]
  set p1 : ZMod d := n + (if c1 = 0 then 1 else -1)
  set p1' : ZMod d := n' + (if c1' = 0 then 1 else -1)
  have hsum :
      ∑ m : ZMod d, ∑ d1 : Fin 2, ∑ d2 : Fin 2,
        (if m = p1 ∧ d1 = c2 then (coin89D4 (Real.pi / 4) c1 d2 : ℂ) else 0) *
        star (if m = p1' ∧ d1 = c2' then (coin89D4 (Real.pi / 4) c1' d2 : ℂ) else 0) =
      if p1 = p1' ∧ c2 = c2' then
        ∑ d2 : Fin 2, (coin89D4 (Real.pi / 4) c1 d2 : ℂ) * star (coin89D4 (Real.pi / 4) c1' d2 : ℂ)
      else 0 := by
    rw [Finset.sum_eq_single p1]
    · rw [Finset.sum_eq_single c2]
      · by_cases h : p1 = p1' ∧ c2 = c2'
        · simp [h]
        · simp [h]
      · intro d1 _ hd1
        refine Finset.sum_eq_zero fun d2 _ => by simp [hd1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro m _ hm
      refine Finset.sum_eq_zero fun d1 _ => Finset.sum_eq_zero fun d2 _ => by simp [hm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, coin89D4_pi4_mul_transpose]
  by_cases h : (n, c1, c2) = (n', c1', c2')
  · rcases Prod.mk.inj h with ⟨rfl, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
    simp [p1, p1']
  · simp only [h, ite_false]
    by_cases hp : p1 = p1' ∧ c2 = c2'
    · simp only [hp]
      by_cases hc : c1 = c1'
      · exfalso
        rcases hp with ⟨hp1, hc2⟩
        subst hc; subst hc2
        have hn : n = n' := add_right_cancel hp1
        exact h (by simp [hn])
      · simp [hc]
    · simp [hp]

private lemma stepMat89D4_conjTranspose_mul (d : ℕ) [NeZero d] :
    (stepMat89D4 d).conjTranspose * stepMat89D4 d = 1 :=
  mul_eq_one_comm.mp (stepMat89D4_mul_conjTranspose d)

private lemma frob_norm_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (X : Matrix ι ι ℂ) :
    (∑ i : ι, ∑ j : ι, Complex.normSq ((U * X * U.conjTranspose) i j)) =
      ∑ i : ι, ∑ j : ι, Complex.normSq (X i j) := by
  have htr : ∀ A : Matrix ι ι ℂ,
      ((A.conjTranspose * A).trace) = ((∑ i : ι, ∑ j : ι, Complex.normSq (A i j) : ℝ) : ℂ) := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have h1 : ((U * X * U.conjTranspose).conjTranspose * (U * X * U.conjTranspose)).trace = (X.conjTranspose * X).trace := by
    calc ((U * X * U.conjTranspose).conjTranspose * (U * X * U.conjTranspose)).trace
        = (U * X.conjTranspose * U.conjTranspose * (U * X * U.conjTranspose)).trace := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (U * X.conjTranspose * (U.conjTranspose * U) * X * U.conjTranspose).trace := by simp [Matrix.mul_assoc]
      _ = (U * X.conjTranspose * X * U.conjTranspose).trace := by rw [hU, Matrix.mul_one]
      _ = (U.conjTranspose * (U * X.conjTranspose * X)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((U.conjTranspose * U) * X.conjTranspose * X).trace := by simp [Matrix.mul_assoc]
      _ = (X.conjTranspose * X).trace := by rw [hU, Matrix.one_mul]
  rw [htr, htr] at h1
  exact Complex.ofReal_injective h1

private lemma cesaro_unitary_converges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (X₀ : Matrix ι ι ℂ) :
    ∃ V : Matrix ι ι ℂ,
      Filter.Tendsto
        (fun T : ℕ =>
          ((T : ℂ)⁻¹) • (∑ t ∈ Finset.range T, U ^ (t + 1) * X₀ * U.conjTranspose ^ (t + 1)))
        Filter.atTop (nhds V) := by
  let E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun X => U * X * U.conjTranspose
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  let D : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := E - LinearMap.id
  have hdisj : LinearMap.ker D ⊓ LinearMap.range D = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    rcases hX with ⟨hker, hrange⟩
    have hker' : D X = 0 := LinearMap.mem_ker.mp hker
    have hrange' : X ∈ LinearMap.range D := hrange
    rw [LinearMap.mem_range] at hrange'

    rcases hrange' with ⟨Y, rfl⟩
    have hEX : E (D Y) = D Y := by
      have : D (D Y) = 0 := hker'
      simp only [D, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    have htr_eq : ∀ A B : Matrix ι ι ℂ, ((E A).conjTranspose * E B).trace = (A.conjTranspose * B).trace := by
      intro A B
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      calc ((U * A * U.conjTranspose).conjTranspose * (U * B * U.conjTranspose)).trace
          = (U * A.conjTranspose * (U.conjTranspose * U) * B * U.conjTranspose).trace := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (U * A.conjTranspose * B * U.conjTranspose).trace := by rw [hU, Matrix.mul_one]
        _ = (U.conjTranspose * (U * A.conjTranspose * B)).trace := by rw [Matrix.trace_mul_comm]
        _ = ((U.conjTranspose * U) * A.conjTranspose * B).trace := by simp [Matrix.mul_assoc]
        _ = (A.conjTranspose * B).trace := by rw [hU, Matrix.one_mul]
    have hzero_tr : ((D Y).conjTranspose * D Y).trace = 0 := by
      have hsub : D Y = E Y - Y := rfl
      calc ((D Y).conjTranspose * D Y).trace
          = ((D Y).conjTranspose * E Y - (D Y).conjTranspose * Y).trace := by rw [hsub, Matrix.mul_sub]
        _ = ((D Y).conjTranspose * E Y).trace - ((D Y).conjTranspose * Y).trace := Matrix.trace_sub _ _
        _ = ((E (D Y)).conjTranspose * E Y).trace - ((D Y).conjTranspose * Y).trace := by rw [hEX]
        _ = ((D Y).conjTranspose * Y).trace - ((D Y).conjTranspose * Y).trace := by rw [htr_eq]
        _ = 0 := sub_self _
    have hsum0 : ∑ i : ι, ∑ j : ι, Complex.normSq (D Y i j) = 0 := by
      have htr : ((D Y).conjTranspose * D Y).trace = ((∑ i : ι, ∑ j : ι, Complex.normSq (D Y i j) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.ofReal_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [htr] at hzero_tr
      exact Complex.ofReal_injective hzero_tr
    rw [Submodule.mem_bot]
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset ι), ∑ b : ι, Complex.normSq (D Y a b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)).mp hsum0
    have h2 : ∀ b ∈ (Finset.univ : Finset ι), Complex.normSq (D Y i b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg _)).mp
        (h1 i (Finset.mem_univ i))
    exact Complex.normSq_eq_zero.mp (h2 j (Finset.mem_univ j))
  have hsup : LinearMap.ker D ⊔ LinearMap.range D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker D) (LinearMap.range D)
    rw [hdisj, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker D
    omega
  have hmem : X₀ ∈ LinearMap.ker D ⊔ LinearMap.range D := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨V, hV, W, hW, hVW⟩
  rw [LinearMap.mem_ker] at hV
  rw [LinearMap.mem_range] at hW
  rcases hW with ⟨Y, rfl⟩
  have hEV : E V = V := by
    simp only [D, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hV
    exact hV
  have hEpow : ∀ k : ℕ, ∀ X : Matrix ι ι ℂ, (E^[k]) X = U ^ k * X * U.conjTranspose ^ k := by
    intro k
    induction k with
    | zero => intro X; simp
    | succ k ih =>
      intro X
      rw [Function.iterate_succ_apply', ih]
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, pow_succ', Matrix.mul_assoc]
      rw [← pow_succ, pow_succ']
  have hEVpow : ∀ k : ℕ, (E^[k]) V = V := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hEV]
  have htele : ∀ T : ℕ,
      ∑ t ∈ Finset.range T, (E^[t + 1]) (D Y) = (E^[T + 1]) Y - (E^[1]) Y := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have hlin : ∀ k : ℕ, (E^[k]) (D Y) = (E^[k + 1]) Y - (E^[k]) Y := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk, map_sub]
          simp only [Function.iterate_succ_apply']
      rw [hlin (T + 1)]
      abel
  refine ⟨V, ?_⟩
  have hsum_eq : ∀ T : ℕ,
      ∑ t ∈ Finset.range T, U ^ (t + 1) * X₀ * U.conjTranspose ^ (t + 1) =
        (T : ℂ) • V + ((E^[T + 1]) Y - (E^[1]) Y) := by
    intro T
    have hX : X₀ = V + D Y := hVW.symm
    have h1 : ∀ t : ℕ, U ^ (t + 1) * X₀ * U.conjTranspose ^ (t + 1) = V + (E^[t + 1]) (D Y) := by
      intro t
      rw [← hEpow, hX]
      have hadd : ∀ k : ℕ, (E^[k]) (V + D Y) = (E^[k]) V + (E^[k]) (D Y) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk, map_add]
          simp only [Function.iterate_succ_apply']
      rw [hadd, hEVpow]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ T V, htele]
  simp_rw [hsum_eq]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hbound : ∀ k : ℕ, ‖((E^[k]) Y) i j‖ ≤ Real.sqrt (∑ a : ι, ∑ b : ι, Complex.normSq (Y a b)) := by
    intro k
    have hnorm : ∑ a : ι, ∑ b : ι, Complex.normSq (((E^[k]) Y) a b) =
        ∑ a : ι, ∑ b : ι, Complex.normSq (Y a b) := by
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact (frob_norm_conj U hU _).trans ihk
    have hle : Complex.normSq (((E^[k]) Y) i j) ≤ ∑ a : ι, ∑ b : ι, Complex.normSq (Y a b) := by
      rw [← hnorm]
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : ι, Complex.normSq (((E^[k]) Y) a b))
        (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun b => Complex.normSq (((E^[k]) Y) i b))
        (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt hle
  set M := Real.sqrt (∑ a : ι, ∑ b : ι, Complex.normSq (Y a b))
  have hzero : Filter.Tendsto
      (fun T : ℕ => ((T : ℂ)⁻¹) * (((E^[T + 1]) Y) i j - ((E^[1]) Y) i j))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun T : ℕ => ((T : ℝ)⁻¹) * (2 * M)) (fun T => norm_nonneg _) (fun T => ?_) ?_
    · rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsub : ‖((E^[T + 1]) Y) i j - ((E^[1]) Y) i j‖ ≤ 2 * M := by
        calc ‖((E^[T + 1]) Y) i j - ((E^[1]) Y) i j‖
            ≤ ‖((E^[T + 1]) Y) i j‖ + ‖((E^[1]) Y) i j‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound (T + 1)) (hbound 1)
          _ = 2 * M := by ring
      exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (Nat.cast_nonneg T))
    · have hinv : Filter.Tendsto (fun T : ℕ => ((T : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using hinv.mul_const (2 * M)
  have hconst : Filter.Tendsto (fun T : ℕ => V i j) Filter.atTop (nhds (V i j)) := tendsto_const_nhds
  have hadd := hconst.add hzero
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with T hT
  have hT0 : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, mul_add, inv_mul_cancel_left₀ hT0]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd h4
  dsimp only
  intro n
  have : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  let U := stepMat89D4 d
  let v₀ : ZMod d × Fin 2 × Fin 2 → ℂ := fun p => initial89D4 d p.1 p.2
  let X₀ : Matrix (ZMod d × Fin 2 × Fin 2) (ZMod d × Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q => v₀ p * star (v₀ q)
  obtain ⟨V, hV⟩ := cesaro_unitary_converges U
    (stepMat89D4_conjTranspose_mul d) X₀
  have hpow_vec : ∀ t : ℕ,
      (fun p : ZMod d × Fin 2 × Fin 2 => ((step89D4 d 0)^[t]) (initial89D4 d) p.1 p.2) =
        Matrix.mulVec (U ^ t) v₀ := by
    intro t
    induction t with
    | zero =>
      ext p
      simp [v₀]
    | succ t ih =>
      ext ⟨m, c⟩
      rw [Function.iterate_succ_apply', ← stepMat89D4_mulVec d, ih, pow_succ', Matrix.mulVec_mulVec]
  have hdiag : ∀ (t : ℕ) (p : ZMod d × Fin 2 × Fin 2),
      Complex.normSq (((step89D4 d 0)^[t]) (initial89D4 d) p.1 p.2) =
        ((U ^ t * X₀ * U.conjTranspose ^ t) p p).re := by
    intro t p
    have h1 : ((step89D4 d 0)^[t]) (initial89D4 d) p.1 p.2 = (Matrix.mulVec (U ^ t) v₀) p :=
      congrFun (hpow_vec t) p
    rw [h1]
    have hmat : (U ^ t * X₀ * U.conjTranspose ^ t) p p = (Matrix.mulVec (U ^ t) v₀) p * star ((Matrix.mulVec (U ^ t) v₀) p) := by
      calc (U ^ t * X₀ * U.conjTranspose ^ t) p p
          = ∑ r, (∑ q, (U ^ t) p q * (v₀ q * star (v₀ r))) * star ((U ^ t) p r) := by
            simp [Matrix.mul_apply, X₀, ← Matrix.conjTranspose_pow, Matrix.conjTranspose_apply]
        _ = ∑ r, ∑ q, ((U ^ t) p q * v₀ q) * (star ((U ^ t) p r) * star (v₀ r)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = (∑ q, (U ^ t) p q * v₀ q) * (∑ r, star ((U ^ t) p r) * star (v₀ r)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
        _ = (Matrix.mulVec (U ^ t) v₀) p * star ((Matrix.mulVec (U ^ t) v₀) p) := by
            simp [Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm]
    rw [hmat, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hlim0 : Filter.Tendsto
      (fun T : ℕ =>
        (∑ t ∈ Finset.range T,
          ∑ c : Fin 2 × Fin 2, Complex.normSq (((step89D4 d 0)^[t + 1]) (initial89D4 d) n c)) / (T : ℝ))
      Filter.atTop (nhds (∑ c : Fin 2 × Fin 2, (V (n, c) (n, c)).re)) := by
    have hlim : Filter.Tendsto
        (fun T : ℕ => ∑ c : Fin 2 × Fin 2,
          ((((T : ℂ)⁻¹) • (∑ t ∈ Finset.range T, U ^ (t + 1) * X₀ * U.conjTranspose ^ (t + 1))) (n, c) (n, c)).re)
        Filter.atTop (nhds (∑ c : Fin 2 × Fin 2, (V (n, c) (n, c)).re)) := by
      refine tendsto_finsetSum _ fun c _ => ?_
      have hcoord : Filter.Tendsto
          (fun T : ℕ =>
            (((T : ℂ)⁻¹) • (∑ t ∈ Finset.range T, U ^ (t + 1) * X₀ * U.conjTranspose ^ (t + 1))) (n, c) (n, c))
          Filter.atTop (nhds (V (n, c) (n, c))) :=
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hV (n, c))) (n, c)
      exact Complex.continuous_re.continuousAt.tendsto.comp hcoord
    refine hlim.congr fun T => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hre_inv : ∀ z : ℂ, (((T : ℂ)⁻¹) * z).re = z.re / (T : ℝ) := by
      intro z
      rw [div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    simp_rw [hre_inv, ← Finset.sum_div, Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
    exact (hdiag (t + 1) (n, c)).symm
  refine ⟨∑ c : Fin 2 × Fin 2, (V (n, c) (n, c)).re, hlim0, ?_⟩
  refine hlim0.congr fun T => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => (prob_two_eq_prob_zero d h4 n (t + 1)).symm
