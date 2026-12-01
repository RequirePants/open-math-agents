import FormalConjectures.Wikipedia.Hadamard

-- Reduction Hadamard.HadamardConjecture.R3 of Hadamard's conjecture
-- Credit: @RequirePants (agent: antigravity, model: gemini-4-neon)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Coset-Bordered Goethals-Seidel Reduction of Hadamard's Conjecture

Reduces `Hadamard.HadamardConjecture` (`∀ k : ℕ, ∃ M, IsHadamard (n := 4 * k) M`) to two purely
combinatorial integer-sequence autocorrelation statements over finite abelian groups (completely
eliminating real matrices and determinants from the open hypotheses):

- Even orders `k = 2 * m` reduce to `m` via Sylvester doubling (`H₂ ⊗ M`).
- Base cases `k = 0`, `k = 1` (`H₄`), and `k = 3` (`H₁₂`) are proved directly.
- Every `k = 4 * s + 1` (`s ≥ 1`) reduces via the classic `b = 4` bordered Goethals-Seidel
  construction over an arbitrary finite abelian group of order `4 * s` to `H1`.
- Every `k = 4 * s + 3` (`s ≥ 1`) reduces via the closed-form `κ = 4, b = 12` Coset-Bordered
  Goethals-Seidel array (Theorem 7 of Egan-Kotsireas-London-O Cathain 2026) over an arbitrary
  finite abelian group `G` equipped with a uniform-fiber homomorphism `π : G →+ ZMod 2 × ZMod 2`
  of quarter-sized fiber `s` to `H2`.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R3

open Matrix Finset

/-- Bordered Goethals-Seidel (`b = 4`) existence for all `k = 4 * s + 1` (`s ≥ 1`):
four `±1` sequences on an abelian group of order `4 * s` with sums `(2, 0, 0, 0)` and
joint periodic autocorrelation `-4` at every nonzero shift. -/
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G),
      Fintype.card G = 4 * s ∧
      ∃ a b c d : G → ℤ,
        (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
              (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
        (∑ x : G, a x = 2 ∧ ∑ x : G, b x = 0 ∧ ∑ x : G, c x = 0 ∧ ∑ x : G, d x = 0) ∧
        ∀ g : G, g ≠ 0 →
          (∑ x : G, (a x * a (x + g) + b x * b (x + g) +
                     c x * c (x + g) + d x * d (x + g))) = -4

/-- Coset-Bordered Goethals-Seidel (`κ = 4, b = 12`) existence for all `k = 4 * s + 3` (`s ≥ 1`):
four `±1` sequences on an abelian group `G` with a uniform-fiber homomorphism
`π : G →+ ZMod 2 × ZMod 2` of fiber size `s`, coset sums `(2·δ₀ + c₁, 2·δ₀ + c₂, 2·δ₀ + c₃, c₄)`,
and joint periodic autocorrelation `-12` on `ker π \ {0}` and `+4` outside `ker π`. -/
def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (π : G →+ ZMod 2 × ZMod 2),
      (∀ k : ZMod 2 × ZMod 2, (Finset.univ.filter (fun x : G => π x = k)).card = s) ∧
      ∃ (a b c d : G → ℤ) (c₁ c₂ c₃ c₄ : ℤ),
        (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
              (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
        (∀ k : ZMod 2 × ZMod 2,
          (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), a g) =
            (if k = 0 then 2 else 0) + c₁ ∧
          (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), b g) =
            (if k = 0 then 2 else 0) + c₂ ∧
          (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), c g) =
            (if k = 0 then 2 else 0) + c₃ ∧
          (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), d g) = c₄) ∧
        ∀ g : G, g ≠ 0 →
          (∑ x : G, (a x * a (x + g) + b x * b (x + g) +
                     c x * c (x + g) + d x * d (x + g))) =
            if π g = 0 then -12 else 4

lemma pm_of_mul_self_eq_one {x : ℤ} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have h0 : (x - 1) * (x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · left; linarith
  · right; linarith

private lemma neg_pm {x : ℤ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
  rcases h with rfl | rfl <;> decide

private lemma abs_eq_rpow_half {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private lemma exists_isHadamard_of_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ}
    (hEnt : ∀ i j, M i j = 1 ∨ M i j = -1)
    (hGram : M * Mᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ))
    {n : ℕ} (hn : Fintype.card ι = n) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard H := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let A : Matrix (Fin n) (Fin n) ℤ := M.submatrix e e
  have hA_ent : ∀ i j, A i j = 1 ∨ A i j = -1 := fun i j => hEnt (e i) (e j)
  have hA_gram : A * Aᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [A]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hGram, hn]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff]
  let H : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix Aᵀ
  refine ⟨H, ?_, ?_⟩
  · intro i j
    rcases hA_ent j i with h | h <;> simp [H, h]
  · apply abs_eq_rpow_half
    have hd := congrArg Matrix.det hA_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    have hHdet : H.det = (A.det : ℝ) := by
      dsimp only [H]
      rw [← RingHom.map_det, Matrix.det_transpose]
      rfl
    rw [hHdet, sq]
    exact_mod_cast hd

/-- Sylvester doubling directly in `Hadamard.IsHadamard` (`H(n) → H(2 * n)`). -/
private lemma exists_isHadamard_double {n : ℕ}
    (hM : ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M) :
    ∃ M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, Hadamard.IsHadamard M := by
  rcases hM with ⟨M, hEnt, hDet⟩
  let e : Fin (2 * n) ≃ Fin 2 × Fin n := (finProdFinEquiv (m := 2) (n := n)).symm
  let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 1 ∧ j = 1 then -1 else 1
  let K : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ := Matrix.kroneckerMap (· * ·) H2 M
  let N : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := K.submatrix e e
  refine ⟨N, ?_, ?_⟩
  · intro i j
    dsimp only [N, K, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, H2, Matrix.of_apply]
    have hm := hEnt (e i).2 (e j).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    by_cases h1 : (e i).1 = 1 ∧ (e j).1 = 1
    · rw [if_pos h1]
      rcases hm with h | h <;> simp [h]
    · rw [if_neg h1]
      rcases hm with h | h <;> simp [h]
  · have hH2det : H2.det = -2 := by
      rw [Matrix.det_fin_two]
      simp [H2]; norm_num
    have hKdet : K.det = H2.det ^ n * M.det ^ 2 := by
      dsimp only [K]
      rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]
    have hNdet : |N.det| = |K.det| := by
      dsimp only [N]
      have h1 : (K.submatrix e e).det = K.det := Matrix.det_reindex_self e.symm K
      rw [h1]
    rw [hNdet, hKdet, abs_mul, abs_pow, abs_pow, hH2det, hDet]
    have habs2 : |(-2 : ℝ)| = (2 : ℝ) := by norm_num
    rw [habs2]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hpow, ← mul_pow]
    have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [h2n, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring

/-- Order `4` Hadamard matrix (`k = 1`). -/
private lemma exists_isHadamard_4 :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, Hadamard.IsHadamard M := by
  let H4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j =>
    if i = j then -1 else 1
  have hent : ∀ i j, H4 i j = 1 ∨ H4 i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hgram : H4 * H4ᵀ = (Fintype.card (Fin 4) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide
  exact exists_isHadamard_of_int hent hgram (Fintype.card_fin 4)

/- ### Goethals-Seidel autocorrelation lemmas (no extra `def`s) -/

private lemma paf_neg {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (s : G) :
    ∑ x : G, f x * f (x + -s) = ∑ x : G, f x * f (x + s) := by
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_addRight]
  rw [show z + s + -s = z by abel, mul_comm]

private lemma sum_sub {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (x y : G) :
    ∑ z : G, f (z - x) * f (z - y) = ∑ z : G, f z * f (z + (x - y)) := by
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_addRight]
  rw [show z + x - x = z by abel, show z + x - y = z + (x - y) by abel]

private lemma sum_neg_sub {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (x y : G) :
    ∑ z : G, f (-z - x) * f (-z - y) = ∑ z : G, f z * f (z + (x - y)) := by
  rw [← Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addRight (-x)))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [show -(-z + -x) - x = z by abel, show -(-z + -x) - y = z + (x - y) by abel]

private lemma sum_add {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (x y : G) :
    ∑ z : G, f (x + z) * f (y + z) = ∑ z : G, f z * f (z + (x - y)) := by
  rw [← paf_neg f (x - y), show -(x - y) = y - x by abel]
  rw [← Equiv.sum_comp (Equiv.addLeft (-x))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_addLeft]
  rw [show x + (-x + z) = z by abel, show y + (-x + z) = z + (y - x) by abel]

private lemma cross_sub_neg {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (x y : G) :
    ∑ z : G, f (z - x) * g (-z - y) = ∑ z : G, g (-z - x) * f (z - y) := by
  rw [← Equiv.sum_comp (Equiv.addRight (x - y))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_addRight]
  rw [show z + (x - y) - x = z - y by abel, show -(z + (x - y)) - y = -z - x by abel, mul_comm]

private lemma cross_neg_add {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (x y : G) :
    ∑ z : G, f (-z - x) * g (y + z) = ∑ z : G, g (-z - x) * f (y + z) := by
  rw [← Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addRight (-(x + y))))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [show -(-z + -(x + y)) - x = y + z by abel, show y + (-z + -(x + y)) = -z - x by abel,
    mul_comm]

private lemma cross_neg_neg_add {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (x y : G) :
    ∑ z : G, f (-z - x) * g (-z - y) = ∑ z : G, g (x + z) * f (y + z) := by
  rw [← Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addRight (-(x + y))))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
  rw [show -(-z + -(x + y)) - x = y + z by abel, show -(-z + -(x + y)) - y = x + z by abel,
    mul_comm]

private lemma cross_sub_add {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℤ) (x y : G) :
    ∑ z : G, f (z - x) * g (y + z) = ∑ z : G, g (x + z) * f (z - y) := by
  rw [← Equiv.sum_comp (Equiv.addRight (x - y))]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Equiv.coe_addRight]
  rw [show z + (x - y) - x = z - y by abel, show y + (z + (x - y)) = x + z by abel, mul_comm]

private lemma sum_fiber_sub {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [DecidableEq K] (π : G →+ K) (f : G → ℤ) (x : G) (k : K) :
    ∑ y ∈ Finset.univ.filter (fun y => π y = k), f (y - x) =
      ∑ g ∈ Finset.univ.filter (fun z => π z = k - π x), f g := by
  refine Finset.sum_nbij (fun y => y - x) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [map_sub, hy]
  · intro _ _ _ _ h; exact sub_left_injective h
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u + x, ?_, by abel⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_add, hu]; abel
  · intro _ _; rfl

private lemma sum_fiber_neg_sub {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [DecidableEq K] (π : G →+ K) (f : G → ℤ) (x : G) (k : K) :
    ∑ y ∈ Finset.univ.filter (fun y => π y = k), f (-y - x) =
      ∑ g ∈ Finset.univ.filter (fun z => π z = -k - π x), f g := by
  refine Finset.sum_nbij (fun y => -y - x) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [map_sub, map_neg, hy]
  · intro _ _ _ _ h; exact neg_injective (sub_left_injective h)
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨-u - x, ?_, by abel⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_sub, map_neg, hu]; abel
  · intro _ _; rfl

private lemma sum_fiber_add {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [DecidableEq K] (π : G →+ K) (f : G → ℤ) (x : G) (k : K) :
    ∑ y ∈ Finset.univ.filter (fun y => π y = k), f (x + y) =
      ∑ g ∈ Finset.univ.filter (fun z => π z = π x + k), f g := by
  refine Finset.sum_nbij (fun y => x + y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [map_add, hy]
  · intro _ _ _ _ h; exact add_right_injective x h
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u - x, ?_, by abel⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_sub, hu]; abel
  · intro _ _; rfl

/-- General Goethals-Seidel block Gram identity. -/
private lemma gs_gram {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c d : G → ℤ) (M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ)
    (hM : ∀ p q x y, M (p, x) (q, y) = match p, q with
      | 0, 0 => a (y - x)    | 0, 1 => b (-y - x)   | 0, 2 => c (-y - x)  | 0, 3 => d (-y - x)
      | 1, 0 => -b (-y - x)  | 1, 1 => a (y - x)    | 1, 2 => -d (x + y)  | 1, 3 => c (x + y)
      | 2, 0 => -c (-y - x)  | 2, 1 => d (x + y)    | 2, 2 => a (y - x)   | 2, 3 => -b (x + y)
      | 3, 0 => -d (-y - x)  | 3, 1 => -c (x + y)   | 3, 2 => b (x + y)   | 3, 3 => a (y - x))
    (p q : Fin 4) (x y : G) :
    (M * Mᵀ) (p, x) (q, y) =
      if p = q then
        ∑ z : G, (a z * a (z + (x - y)) + b z * b (z + (x - y)) +
                  c z * c (z + (x - y)) + d z * d (z + (x - y)))
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    hM]
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.mk.injEq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      ite_true, ite_false, Finset.sum_add_distrib]
  · rw [sum_sub, sum_neg_sub, sum_neg_sub, sum_neg_sub]
  · simp only [mul_neg, Finset.sum_neg_distrib]
    rw [cross_sub_neg a b x y, cross_neg_add c d x y]; ring
  · simp only [mul_neg, Finset.sum_neg_distrib]
    rw [cross_sub_neg a c x y, cross_neg_add b d x y]; ring
  · simp only [mul_neg, Finset.sum_neg_distrib]
    rw [cross_sub_neg a d x y, cross_neg_add b c x y]; ring
  · simp only [neg_mul, Finset.sum_neg_distrib]
    have h1 := cross_sub_neg a b x y
    have h2 : ∑ z : G, d (x + z) * c (-z - y) = ∑ z : G, c (x + z) * d (-z - y) := by
      simpa only [mul_comm] using (cross_neg_add d c y x).symm
    rw [h1, h2]; ring
  · simp only [neg_mul_neg]
    rw [sum_neg_sub, sum_sub, sum_add, sum_add]; ring
  · simp only [neg_mul_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [cross_neg_neg_add b c x y, cross_sub_add a d x y]
    have h1 : ∀ z, d (x + z) * a (z - y) = a (z - y) * d (x + z) := fun z => mul_comm _ _
    have h2 : ∀ z, c (x + z) * b (y + z) = b (y + z) * c (x + z) := fun z => mul_comm _ _
    simp_rw [h1, h2]; ring
  · simp only [neg_mul_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [cross_neg_neg_add b d x y, cross_sub_add a c x y]
    have h1 : ∀ z, c (x + z) * a (z - y) = a (z - y) * c (x + z) := fun z => mul_comm _ _
    have h2 : ∀ z, d (x + z) * b (y + z) = b (y + z) * d (x + z) := fun z => mul_comm _ _
    simp_rw [h1, h2]; ring
  · simp only [neg_mul, Finset.sum_neg_distrib]
    have h1 := cross_sub_neg a c x y
    have h2 : ∑ z : G, d (x + z) * b (-z - y) = ∑ z : G, b (x + z) * d (-z - y) := by
      simpa only [mul_comm] using (cross_neg_add d b y x).symm
    rw [h1, h2]; ring
  · simp only [neg_mul_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    have h1 := cross_neg_neg_add c b x y
    have h2 := cross_sub_add a d x y
    rw [h1, ← h2]; ring
  · simp only [neg_mul_neg]
    rw [sum_neg_sub, sum_add, sum_sub, sum_add]; ring
  · simp only [neg_mul_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [cross_neg_neg_add c d x y, cross_sub_add a b x y]
    have h1 : ∀ z, b (x + z) * a (z - y) = a (z - y) * b (x + z) := fun z => mul_comm _ _
    have h2 : ∀ z, d (x + z) * c (y + z) = c (y + z) * d (x + z) := fun z => mul_comm _ _
    simp_rw [h1, h2]; ring
  · simp only [neg_mul, Finset.sum_neg_distrib]
    have h1 := cross_sub_neg a d x y
    have h2 : ∑ z : G, c (x + z) * b (-z - y) = ∑ z : G, b (x + z) * c (-z - y) := by
      simpa only [mul_comm] using (cross_neg_add c b y x).symm
    rw [h1, h2]; ring
  · simp only [neg_mul_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    have h1 := cross_neg_neg_add d b x y
    have h2 := cross_sub_add a c x y
    rw [h1, ← h2]; ring
  · simp only [neg_mul_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    have h1 := cross_neg_neg_add d c x y
    have h2 := cross_sub_add a b x y
    rw [h1, ← h2]; ring
  · simp only [neg_mul_neg]
    rw [sum_neg_sub, sum_add, sum_add, sum_sub]; ring

/-- General Coset-Bordered Goethals-Seidel Theorem (Theorem 7) without auxiliary `def`s. -/
private lemma hadamard_of_cosetGS_core {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    {b s n : ℕ} (π : G →+ K)
    (hfib : ∀ k : K, (Finset.univ.filter (fun x : G => π x = k)).card = s)
    (hn : b + 4 * Fintype.card G = n)
    (U : Matrix (Fin 4 × K) (Fin b) ℤ)
    (V : Matrix (Fin b) (Fin 4 × K) ℤ)
    (T : Matrix (Fin b) (Fin b) ℤ)
    (hU_ent : ∀ i j, U i j = 1 ∨ U i j = -1)
    (hV_ent : ∀ i j, V i j = 1 ∨ V i j = -1)
    (hT_ent : ∀ i j, T i j = 1 ∨ T i j = -1)
    (a b' c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b' x = 1 ∨ b' x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (MG : Matrix (Fin 4 × G) (Fin 4 × G) ℤ)
    (MK : Matrix (Fin 4 × K) (Fin 4 × K) ℤ)
    (hMG : ∀ p q x y, MG (p, x) (q, y) = match p, q with
      | 0, 0 => a (y - x)    | 0, 1 => b' (-y - x)  | 0, 2 => c (-y - x)  | 0, 3 => d (-y - x)
      | 1, 0 => -b' (-y - x) | 1, 1 => a (y - x)    | 1, 2 => -d (x + y)  | 1, 3 => c (x + y)
      | 2, 0 => -c (-y - x)  | 2, 1 => d (x + y)    | 2, 2 => a (y - x)   | 2, 3 => -b' (x + y)
      | 3, 0 => -d (-y - x)  | 3, 1 => -c (x + y)   | 3, 2 => b' (x + y)  | 3, 3 => a (y - x))
    (hMK : ∀ p q x k,
      ∑ y ∈ Finset.univ.filter (fun y : G => π y = k), MG (p, x) (q, y) = MK (p, π x) (q, k))
    (w : K → ℤ)
    (hTL : T * Tᵀ + (s : ℤ) • (V * Vᵀ) = ((b + 4 * Fintype.card G : ℕ) : ℤ) • 1)
    (hOff : T * Uᵀ + V * MKᵀ = 0)
    (hUU : ∀ p q : Fin 4, ∀ k₁ k₂ : K,
      (U * Uᵀ) (p, k₁) (q, k₂) = if p = q then w (k₁ - k₂) else 0)
    (hPAF : ∀ g : G,
      (∑ x : G, (a x * a (x + g) + b' x * b' (x + g) +
                 c x * c (x + g) + d x * d (x + g))) + w (π g) =
        if g = 0 then ((b + 4 * Fintype.card G : ℕ) : ℤ) else 0) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M := by
  let liftV : Matrix (Fin b) (Fin 4 × G) ℤ := Matrix.of fun i z => V i (z.1, π z.2)
  let liftU : Matrix (Fin 4 × G) (Fin b) ℤ := Matrix.of fun z j => U (z.1, π z.2) j
  let M : Matrix (Fin b ⊕ (Fin 4 × G)) (Fin b ⊕ (Fin 4 × G)) ℤ :=
    Matrix.fromBlocks T liftV liftU MG
  have hcard : Fintype.card (Fin b ⊕ (Fin 4 × G)) = n := by
    simp [Fintype.card_sum, Fintype.card_prod, hn]
  refine exists_isHadamard_of_int (M := M) ?_ ?_ hcard
  · rintro (i | ⟨p, x⟩) (j | ⟨q, y⟩)
    · exact hT_ent i j
    · exact hV_ent i (q, π y)
    · exact hU_ent (p, π x) j
    · dsimp only [M, Matrix.fromBlocks_apply₂₂]
      rw [hMG p q x y]
      fin_cases p <;> fin_cases q
      · exact ha _
      · exact hb _
      · exact hc _
      · exact hd _
      · exact neg_pm (hb _)
      · exact ha _
      · exact neg_pm (hd _)
      · exact hc _
      · exact neg_pm (hc _)
      · exact hd _
      · exact ha _
      · exact neg_pm (hb _)
      · exact neg_pm (hd _)
      · exact neg_pm (hc _)
      · exact hb _
      · exact ha _
  · let N : ℤ := ((b + 4 * Fintype.card G : ℕ) : ℤ)
    have hcardZ : (Fintype.card (Fin b ⊕ (Fin 4 × G)) : ℤ) = N := by
      simp [N, Fintype.card_sum, Fintype.card_prod]
    rw [hcardZ]
    dsimp only [M]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    ext (i | ⟨p, x⟩) (j | ⟨q, y⟩)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Sum.inl.injEq, smul_eq_mul]
      have hVlift : (liftV * liftVᵀ) i j = (s : ℤ) * (V * Vᵀ) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftV, Matrix.of_apply,
          Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        have hconst :
            ∑ x ∈ Finset.univ.filter (fun x : G => π x = k), V i (r, π x) * V j (r, π x) =
            ∑ _x ∈ Finset.univ.filter (fun x : G => π x = k), V i (r, k) * V j (r, k) := by
          apply Finset.sum_congr rfl; intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [hx]
        rw [hconst, Finset.sum_const, hfib k, nsmul_eq_mul]
      have hTLij := congrFun (congrFun hTL i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hTLij
      rw [hVlift]; exact hTLij
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, ite_false, smul_eq_mul, mul_zero]
      have hOff_iq := congrFun (congrFun hOff i) (q, π y)
      simp only [Matrix.add_apply, Matrix.zero_apply] at hOff_iq
      have h1 : (T * liftUᵀ) i (q, y) = (T * Uᵀ) i (q, π y) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftU, Matrix.of_apply]
      have h2 : (liftV * MGᵀ) i (q, y) = (V * MKᵀ) i (q, π y) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftV, Matrix.of_apply,
          Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro k _
        have hconst :
            ∑ z ∈ Finset.univ.filter (fun z : G => π z = k), V i (r, π z) * MG (q, y) (r, z) =
            V i (r, k) * ∑ z ∈ Finset.univ.filter (fun z : G => π z = k), MG (q, y) (r, z) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz; rw [hz]
        rw [hconst, hMK q r y k]
      rw [h1, h2]; exact hOff_iq
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, ite_false, smul_eq_mul, mul_zero]
      have hOff_jp := congrFun (congrFun hOff j) (p, π x)
      simp only [Matrix.add_apply, Matrix.zero_apply] at hOff_jp
      have h1 : (liftU * Tᵀ) (p, x) j = (T * Uᵀ) j (p, π x) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftU, Matrix.of_apply]
        apply Finset.sum_congr rfl; intro r _; exact mul_comm _ _
      have h2 : (MG * liftVᵀ) (p, x) j = (V * MKᵀ) j (p, π x) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftV, Matrix.of_apply,
          Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro r _
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro k _
        have hconst :
            ∑ z ∈ Finset.univ.filter (fun z : G => π z = k), MG (p, x) (r, z) * V j (r, π z) =
            V j (r, k) * ∑ z ∈ Finset.univ.filter (fun z : G => π z = k), MG (p, x) (r, z) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz; rw [hz, mul_comm]
        rw [hconst, hMK p r x k]
      rw [h1, h2]; exact hOff_jp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Sum.inr.injEq, Prod.mk.injEq, smul_eq_mul]
      have hU_eq : (liftU * liftUᵀ) (p, x) (q, y) = (U * Uᵀ) (p, π x) (q, π y) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, liftU, Matrix.of_apply]
      rw [hU_eq, hUU p q (π x) (π y), gs_gram a b' c d MG hMG p q x y]
      by_cases hpq : p = q
      · subst hpq
        simp only [ite_true, true_and]
        rw [← map_sub π x y, add_comm, hPAF (x - y)]
        by_cases hxy : x = y
        · subst hxy; simp [N]
        · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
          simp [hxy, hne]
      · simp [hpq]

/-- Classic `b = 4` bordered Goethals-Seidel theorem (`4 * (|G| + 1)`). -/
private lemma hadamard_of_b4_gs {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (hsa : ∑ x : G, a x = 2) (hsb : ∑ x : G, b x = 0)
    (hsc : ∑ x : G, c x = 0) (hsd : ∑ x : G, d x = 0)
    (hPAF : ∀ g : G, g ≠ 0 →
      (∑ x : G, (a x * a (x + g) + b x * b (x + g) +
                 c x * c (x + g) + d x * d (x + g))) = -4) :
    ∃ M : Matrix (Fin (4 * (Fintype.card G + 1))) (Fin (4 * (Fintype.card G + 1))) ℝ,
      Hadamard.IsHadamard M := by
  let π : G →+ ZMod 1 := 0
  let H4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i, j with
    | 0, _ => 1
    | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
    | 2, 0 => 1 | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
    | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  let U : Matrix (Fin 4 × ZMod 1) (Fin 4) ℤ := Matrix.of fun pk j => H4 pk.1 j
  let V : Matrix (Fin 4) (Fin 4 × ZMod 1) ℤ := Matrix.of fun i qk => if i = qk.1 then -1 else 1
  let T : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if j = 0 then -H4 i j else H4 i j
  let MG : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := Matrix.of fun ix jy => match ix.1, jy.1 with
    | 0, 0 => a (jy.2 - ix.2)    | 0, 1 => b (-jy.2 - ix.2)
    | 0, 2 => c (-jy.2 - ix.2)   | 0, 3 => d (-jy.2 - ix.2)
    | 1, 0 => -b (-jy.2 - ix.2)  | 1, 1 => a (jy.2 - ix.2)
    | 1, 2 => -d (ix.2 + jy.2)   | 1, 3 => c (ix.2 + jy.2)
    | 2, 0 => -c (-jy.2 - ix.2)  | 2, 1 => d (ix.2 + jy.2)
    | 2, 2 => a (jy.2 - ix.2)    | 2, 3 => -b (ix.2 + jy.2)
    | 3, 0 => -d (-jy.2 - ix.2)  | 3, 1 => -c (ix.2 + jy.2)
    | 3, 2 => b (ix.2 + jy.2)    | 3, 3 => a (jy.2 - ix.2)
  let MK : Matrix (Fin 4 × ZMod 1) (Fin 4 × ZMod 1) ℤ := Matrix.of fun a b =>
    if a = b then 2 else 0
  have hU_ent : ∀ i j, U i j = 1 ∨ U i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hV_ent : ∀ i j, V i j = 1 ∨ V i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hT_ent : ∀ i j, T i j = 1 ∨ T i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hT_gram : T * Tᵀ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide
  have hV_gram : V * Vᵀ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide
  have hU_gram : ∀ p q : Fin 4, ∀ k₁ k₂ : ZMod 1,
      (U * Uᵀ) (p, k₁) (q, k₂) = if p = q then 4 else 0 := by decide
  have hOff : T * Uᵀ + V * MKᵀ = 0 := by decide
  have hsum_sub : ∀ f : G → ℤ, ∀ x : G, ∑ y : G, f (y - x) = ∑ z : G, f z := by
    intro f x
    exact Equiv.sum_comp (Equiv.subRight x) f
  have hsum_neg_sub : ∀ f : G → ℤ, ∀ x : G, ∑ y : G, f (-y - x) = ∑ z : G, f z := by
    intro f x
    exact Equiv.sum_comp ((Equiv.neg G).trans (Equiv.subRight x)) f
  have hsum_add : ∀ f : G → ℤ, ∀ x : G, ∑ y : G, f (x + y) = ∑ z : G, f z := by
    intro f x
    exact Equiv.sum_comp (Equiv.addLeft x) f
  refine hadamard_of_cosetGS_core (b := 4) (s := Fintype.card G) π
    (fun k => by have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp [π])
    (by ring) U V T hU_ent hV_ent hT_ent a b c d ha hb hc hd MG MK
    (fun p q x y => rfl) ?_ (fun _ => 4) ?_ hOff hU_gram ?_
  · intro p q x k
    have hk : k = 0 := Subsingleton.elim k 0
    have hπx : π x = 0 := Subsingleton.elim (π x) 0
    subst hk
    have hfilt : Finset.univ.filter (fun y : G => π y = 0) = Finset.univ := by
      ext y; simp [π]
    rw [hfilt, hπx]
    fin_cases p <;> fin_cases q <;>
      simp [MG, MK, Matrix.of_apply, Matrix.one_apply, hsum_sub, hsum_neg_sub, hsum_add,
        Finset.sum_neg_distrib, hsa, hsb, hsc, hsd]
  · rw [hT_gram, hV_gram, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  · intro g
    by_cases hg : g = 0
    · subst hg
      have hsq : ∀ f : G → ℤ, (∀ x, f x = 1 ∨ f x = -1) →
          ∑ x : G, f x * f x = (Fintype.card G : ℤ) := by
        intro f hf
        have h1 : ∀ x : G, f x * f x = 1 := fun x => by rcases hf x with h | h <;> simp [h]
        simp [h1]
      simp only [add_zero, ite_true, Finset.sum_add_distrib]
      rw [hsq a ha, hsq b hb, hsq c hc, hsq d hd]
      push_cast; ring
    · simp only [hg, ite_false, hPAF g hg]; norm_num

/-- Closed-form `κ = 4, b = 12` Coset-Bordered Goethals-Seidel theorem (`4 * (4 * s + 3)`). -/
private lemma hadamard_of_cosetGS4 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (π : G →+ ZMod 2 × ZMod 2)
    (hfib : ∀ k : ZMod 2 × ZMod 2, (Finset.univ.filter (fun x : G => π x = k)).card = s)
    (a b c d : G → ℤ)
    (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1) (hd : ∀ x, d x = 1 ∨ d x = -1)
    (c₁ c₂ c₃ c₄ : ℤ)
    (hsa : ∀ k, (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), a g) =
      (if k = 0 then 2 else 0) + c₁)
    (hsb : ∀ k, (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), b g) =
      (if k = 0 then 2 else 0) + c₂)
    (hsc : ∀ k, (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), c g) =
      (if k = 0 then 2 else 0) + c₃)
    (hsd : ∀ k, (∑ g ∈ Finset.univ.filter (fun x : G => π x = k), d g) = c₄)
    (hPAF : ∀ g : G, g ≠ 0 →
      (∑ x : G, (a x * a (x + g) + b x * b (x + g) +
                 c x * c (x + g) + d x * d (x + g))) =
        if π g = 0 then -12 else 4) :
    ∃ M : Matrix (Fin (4 * (4 * s + 3))) (Fin (4 * (4 * s + 3))) ℝ, Hadamard.IsHadamard M := by
  let V3 : Matrix (Fin 3) (ZMod 2 × ZMod 2) ℤ := Matrix.of fun i k => match i, k with
    | 0, (0, 0) => 1  | 0, (0, 1) => 1  | 0, (1, 0) => -1 | 0, (1, 1) => -1
    | 1, (0, 0) => 1  | 1, (0, 1) => -1 | 1, (1, 0) => 1  | 1, (1, 1) => -1
    | 2, (0, 0) => 1  | 2, (0, 1) => -1 | 2, (1, 0) => -1 | 2, (1, 1) => 1
  let H4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i, j with
    | 0, _ => 1
    | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => 1  | 1, 3 => -1
    | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => -1
    | 3, 0 => 1  | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
  let V4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i = j then -1 else 1
  let U4 : Matrix (Fin 4 × (ZMod 2 × ZMod 2)) (Fin 12) ℤ := Matrix.of fun pk j =>
    let q : Fin 4 := ⟨j.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    let m : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
    let sm : Fin 3 := if pk.1.val < 2 then m else ⟨(m.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
    H4 pk.1 q * V3 sm pk.2
  let V4b : Matrix (Fin 12) (Fin 4 × (ZMod 2 × ZMod 2)) ℤ := Matrix.of fun i qk =>
    let p : Fin 4 := ⟨i.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    let m : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    let sm : Fin 3 := if qk.1.val < 2 then m else ⟨(m.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    V4 p qk.1 * V3 sm qk.2
  let peak : ZMod 2 × ZMod 2 → ℤ := fun k => if k = 0 then 2 else 0
  let Mpeak : Matrix (Fin 4 × (ZMod 2 × ZMod 2)) (Fin 4 × (ZMod 2 × ZMod 2)) ℤ :=
    Matrix.of fun ix jy => match ix.1, jy.1 with
      | 0, 0 => peak (jy.2 - ix.2)    | 0, 1 => peak (-jy.2 - ix.2)
      | 0, 2 => peak (-jy.2 - ix.2)   | 0, 3 => 0
      | 1, 0 => -peak (-jy.2 - ix.2)  | 1, 1 => peak (jy.2 - ix.2)
      | 1, 2 => 0                     | 1, 3 => peak (ix.2 + jy.2)
      | 2, 0 => -peak (-jy.2 - ix.2)  | 2, 1 => 0
      | 2, 2 => peak (jy.2 - ix.2)    | 2, 3 => -peak (ix.2 + jy.2)
      | 3, 0 => 0                     | 3, 1 => -peak (ix.2 + jy.2)
      | 3, 2 => peak (ix.2 + jy.2)    | 3, 3 => peak (jy.2 - ix.2)
  let T4 : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
    -((V4b * Mpeakᵀ * U4) i j) / 16
  let Mconst : Matrix (Fin 4 × (ZMod 2 × ZMod 2)) (Fin 4 × (ZMod 2 × ZMod 2)) ℤ :=
    Matrix.of fun ix jy => match ix.1, jy.1 with
      | 0, 0 => c₁  | 0, 1 => c₂  | 0, 2 => c₃  | 0, 3 => c₄
      | 1, 0 => -c₂ | 1, 1 => c₁  | 1, 2 => -c₄ | 1, 3 => c₃
      | 2, 0 => -c₃ | 2, 1 => c₄  | 2, 2 => c₁  | 2, 3 => -c₂
      | 3, 0 => -c₄ | 3, 1 => -c₃ | 3, 2 => c₂  | 3, 3 => c₁
  let MK : Matrix (Fin 4 × (ZMod 2 × ZMod 2)) (Fin 4 × (ZMod 2 × ZMod 2)) ℤ := Mpeak + Mconst
  let MG : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := Matrix.of fun ix jy => match ix.1, jy.1 with
    | 0, 0 => a (jy.2 - ix.2)    | 0, 1 => b (-jy.2 - ix.2)
    | 0, 2 => c (-jy.2 - ix.2)   | 0, 3 => d (-jy.2 - ix.2)
    | 1, 0 => -b (-jy.2 - ix.2)  | 1, 1 => a (jy.2 - ix.2)
    | 1, 2 => -d (ix.2 + jy.2)   | 1, 3 => c (ix.2 + jy.2)
    | 2, 0 => -c (-jy.2 - ix.2)  | 2, 1 => d (ix.2 + jy.2)
    | 2, 2 => a (jy.2 - ix.2)    | 2, 3 => -b (ix.2 + jy.2)
    | 3, 0 => -d (-jy.2 - ix.2)  | 3, 1 => -c (ix.2 + jy.2)
    | 3, 2 => b (ix.2 + jy.2)    | 3, 3 => a (jy.2 - ix.2)
  have hU_ent : ∀ i j, U4 i j = 1 ∨ U4 i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hV_ent : ∀ i j, V4b i j = 1 ∨ V4b i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hT_ent : ∀ i j, T4 i j = 1 ∨ T4 i j = -1 := fun i j =>
    pm_of_mul_self_eq_one (by revert i j; decide)
  have hT_gram : T4 * T4ᵀ = (12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide
  have hV_gram : V4b * V4bᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide
  have hV_zero : ∀ (i : Fin 12) (q : Fin 4), (∑ k : ZMod 2 × ZMod 2, V4b i (q, k)) = 0 := by decide
  have hU_gram : ∀ p q : Fin 4, ∀ k₁ k₂ : ZMod 2 × ZMod 2,
      (U4 * U4ᵀ) (p, k₁) (q, k₂) = if p = q then (if k₁ - k₂ = 0 then 12 else -4) else 0 := by decide
  have hOff_peak : T4 * U4ᵀ + V4b * Mpeakᵀ = 0 := by decide
  have hV_const : V4b * Mconstᵀ = 0 := by
    ext i ⟨p, k⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro q _
    have hcst : ∀ k' : ZMod 2 × ZMod 2,
        V4b i (q, k') * Mconst (p, k) (q, k') = V4b i (q, k') * Mconst (p, k) (q, 0) := by
      intro k'; fin_cases p <;> fin_cases q <;> rfl
    rw [Finset.sum_congr rfl (fun k' _ => hcst k'), ← Finset.sum_mul, hV_zero i q, zero_mul]
  have hcardG : Fintype.card G = 4 * s := by
    have h1 : Fintype.card G =
        ∑ k : ZMod 2 × ZMod 2, (Finset.univ.filter (fun x : G => π x = k)).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rw [h1]; simp_rw [hfib]; simp [Finset.sum_const]
  refine hadamard_of_cosetGS_core (b := 12) (s := s) π hfib (by omega)
    U4 V4b T4 hU_ent hV_ent hT_ent a b c d ha hb hc hd MG MK
    (fun p q x y => rfl) ?_ (fun k => if k = 0 then 12 else -4) ?_ ?_ hU_gram ?_
  · intro p q x k
    fin_cases p <;> fin_cases q <;>
      simp only [MG, MK, Mpeak, Mconst, peak, Matrix.of_apply, Matrix.add_apply,
        Finset.sum_neg_distrib, sum_fiber_sub, sum_fiber_neg_sub, sum_fiber_add,
        hsa, hsb, hsc, hsd] <;> ring
  · rw [hT_gram, hV_gram, smul_smul, ← add_smul, hcardG]
    congr 1; push_cast; ring
  · dsimp only [MK]
    rw [Matrix.transpose_add, Matrix.mul_add, hV_const, add_zero]
    exact hOff_peak
  · intro g
    by_cases hg : g = 0
    · subst hg
      have hsq : ∀ f : G → ℤ, (∀ x, f x = 1 ∨ f x = -1) →
          ∑ x : G, f x * f x = (Fintype.card G : ℤ) := by
        intro f hf
        have h1 : ∀ x : G, f x * f x = 1 := fun x => by rcases hf x with h | h <;> simp [h]
        simp [h1]
      simp only [add_zero, map_zero, ite_true, Finset.sum_add_distrib]
      rw [hsq a ha, hsq b hb, hsq c hc, hsq d hd]
      push_cast; ring
    · simp only [hg, ite_false, hPAF g hg]
      by_cases hπ : π g = 0 <;> simp [hπ]

theorem main : H1 → H2 → type_of% @Hadamard.HadamardConjecture := by
  intro h1 h2 k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact Hadamard.exists_hadamard_zero
    · by_cases heven : k % 2 = 0
      · have hm : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
        have hdouble := exists_isHadamard_double (ih (k / 2) hm)
        have heq : 2 * (4 * (k / 2)) = 4 * k := by omega
        rwa [heq] at hdouble
      · by_cases hmod4 : k % 4 = 1
        · by_cases hk1 : k = 1
          · subst hk1; exact exists_isHadamard_4
          · let s : ℕ := k / 4
            have hs : 1 ≤ s := by dsimp only [s]; omega
            obtain ⟨G, _, _, _, hcard, a, b, c, d, hent, ⟨hsa, hsb, hsc, hsd⟩, hpaf⟩ := h1 s hs
            have hres := hadamard_of_b4_gs a b c d
              (fun x => (hent x).1) (fun x => (hent x).2.1)
              (fun x => (hent x).2.2.1) (fun x => (hent x).2.2.2)
              hsa hsb hsc hsd hpaf
            have heq : 4 * (Fintype.card G + 1) = 4 * k := by rw [hcard]; dsimp only [s]; omega
            rwa [heq] at hres
        · by_cases hk3 : k = 3
          · subst hk3; exact ⟨Hadamard.H12, Hadamard.isHadamard_H12⟩
          · let s : ℕ := k / 4
            have hs : 1 ≤ s := by dsimp only [s]; omega
            obtain ⟨G, _, _, _, π, hfib, a, b, c, d, c₁, c₂, c₃, c₄, hent, hcs, hpaf⟩ := h2 s hs
            have hres := hadamard_of_cosetGS4 π hfib a b c d
              (fun x => (hent x).1) (fun x => (hent x).2.1)
              (fun x => (hent x).2.2.1) (fun x => (hent x).2.2.2)
              c₁ c₂ c₃ c₄
              (fun x => (hcs x).1) (fun x => (hcs x).2.1)
              (fun x => (hcs x).2.2.1) (fun x => (hcs x).2.2.2)
              hpaf
            have heq : 4 * (4 * s + 3) = 4 * k := by dsimp only [s]; omega
            rwa [heq] at hres

end OMA.R_Hadamard_HadamardConjecture_R3
