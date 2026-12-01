import FormalConjectures.Arxiv.«math.0608009».DixmierConjecture
import Mathlib

/-!
# Proof of `Arxiv.«math.0608009».dixmier_conjecture.variants.poisson_implication`

We prove that if the Poisson conjecture in dimension `n` holds over every field of
characteristic zero, then so does the Dixmier conjecture in dimension `n`
(Adjamagbo–van den Essen, Theorem 7).
-/

namespace DixmierPoissonProof

open MvPolynomial

/- ## Section 1: Universal Property, Base Change, and Monomial Products -/

noncomputable abbrev xGen (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : WeylAlgebra R (Fin n) :=
  WeylAlgebra.of R (Sum.inl i)

noncomputable abbrev yGen (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : WeylAlgebra R (Fin n) :=
  WeylAlgebra.of R (Sum.inr i)

/-- Universal property of `WeylAlgebra R (Fin n)`. -/
noncomputable def weylLift {R : Type*} [CommRing R] {n : ℕ}
    {A : Type*} [Ring A] [Algebra R A]
    (f : Fin n ⊕ Fin n → A)
    (hxx : ∀ i j, f (Sum.inl i) * f (Sum.inl j) = f (Sum.inl j) * f (Sum.inl i))
    (hyy : ∀ i j, f (Sum.inr i) * f (Sum.inr j) = f (Sum.inr j) * f (Sum.inr i))
    (hxy_ne : ∀ {i j}, i ≠ j → f (Sum.inl i) * f (Sum.inr j) = f (Sum.inr j) * f (Sum.inl i))
    (hxy_self : ∀ i, f (Sum.inl i) * f (Sum.inr i) = f (Sum.inr i) * f (Sum.inl i) + 1) :
    WeylAlgebra R (Fin n) →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro a b h
    cases h with
    | inl_mul_comm i j => simpa using hxx i j
    | inr_mul_comm i j => simpa using hyy i j
    | inl_mul_inr_of_ne hij => simpa using hxy_ne hij
    | inl_mul_inr_self i => simpa using hxy_self i⟩

@[simp]
lemma weylLift_of {R : Type*} [CommRing R] {n : ℕ}
    {A : Type*} [Ring A] [Algebra R A]
    (f : Fin n ⊕ Fin n → A) (hxx hyy hxy_ne hxy_self) (v : Fin n ⊕ Fin n) :
    weylLift f hxx hyy hxy_ne hxy_self (WeylAlgebra.of R v) = f v := by
  change (RingQuot.liftAlgHom R _ : WeylAlgebra R (Fin n) →ₐ[R] A)
    (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R v)) = f v
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply f v

lemma weyl_algHom_ext {R : Type*} [CommRing R] {n : ℕ}
    {A : Type*} [Ring A] [Algebra R A]
    {g₁ g₂ : WeylAlgebra R (Fin n) →ₐ[R] A}
    (h : ∀ v, g₁ (WeylAlgebra.of R v) = g₂ (WeylAlgebra.of R v)) :
    g₁ = g₂ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext v
  exact h v

/-- Base-change ring homomorphism on Weyl algebras induced by a ring homomorphism `g : R →+* S`. -/
noncomputable def weylMap {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (g : R →+* S) :
    WeylAlgebra R (Fin n) →+* WeylAlgebra S (Fin n) :=
  letI : Algebra R (WeylAlgebra S (Fin n)) := Algebra.compHom (WeylAlgebra S (Fin n)) g
  (weylLift (R := R) (WeylAlgebra.of S)
    (WeylAlgebra.of_inl_mul_comm S)
    (WeylAlgebra.of_inr_mul_comm S)
    (fun h => WeylAlgebra.of_inl_mul_of_inr_of_ne S h)
    (WeylAlgebra.of_inl_mul_of_inr_self S)).toRingHom

@[simp]
lemma weylMap_of {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (v : Fin n ⊕ Fin n) :
    weylMap g (WeylAlgebra.of R v) = WeylAlgebra.of S v := by
  let _ : Algebra R (WeylAlgebra S (Fin n)) := Algebra.compHom (WeylAlgebra S (Fin n)) g
  exact weylLift_of (R := R) (WeylAlgebra.of S) _ _ _ _ v

@[simp]
lemma weylMap_algebraMap {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (r : R) :
    weylMap g (algebraMap R (WeylAlgebra R (Fin n)) r) =
      algebraMap S (WeylAlgebra S (Fin n)) (g r) := by
  let _ : Algebra R (WeylAlgebra S (Fin n)) := Algebra.compHom (WeylAlgebra S (Fin n)) g
  exact AlgHom.commutes (weylLift (R := R) (WeylAlgebra.of S) _ _ _ _) r

lemma weylMap_smul {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (r : R) (a : WeylAlgebra R (Fin n)) :
    weylMap g (r • a) = g r • weylMap g a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, weylMap_algebraMap]

lemma weylMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}
    (g₂ : S →+* T) (g₁ : R →+* S) (a : WeylAlgebra R (Fin n)) :
    weylMap (g₂.comp g₁) a = weylMap g₂ (weylMap g₁ a) := by
  let _ : Algebra R (WeylAlgebra T (Fin n)) := Algebra.compHom (WeylAlgebra T (Fin n)) (g₂.comp g₁)
  let h₁ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra T (Fin n) :=
    { weylMap (g₂.comp g₁) with commutes' := weylMap_algebraMap (g₂.comp g₁) }
  let h₂ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra T (Fin n) :=
    { (weylMap g₂).comp (weylMap g₁) with
      commutes' := fun r => by
        change weylMap g₂ (weylMap g₁ (algebraMap R _ r)) = _
        rw [weylMap_algebraMap, weylMap_algebraMap]
        rfl }
  have heq : h₁ = h₂ := weyl_algHom_ext fun v => by
    change weylMap (g₂.comp g₁) (WeylAlgebra.of R v) = weylMap g₂ (weylMap g₁ (WeylAlgebra.of R v))
    simp
  exact congrArg (fun f => f a) heq

/-- Base change of an endomorphism of `WeylAlgebra R (Fin n)` along `g : R →+* S`. -/
noncomputable def weylBaseChange {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)) :
    WeylAlgebra S (Fin n) →ₐ[S] WeylAlgebra S (Fin n) :=
  weylLift (fun v => weylMap g (φ (WeylAlgebra.of R v)))
    (fun i j => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_comm])
    (fun i j => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, WeylAlgebra.of_inr_mul_comm])
    (fun hij => by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_of_inr_of_ne R hij])
    (fun i => by
      rw [← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_of_inr_self, map_add, map_mul, map_one,
        map_add, map_mul, map_one])

lemma weylMap_end {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n))
    (a : WeylAlgebra R (Fin n)) :
    weylMap g (φ a) = weylBaseChange g φ (weylMap g a) := by
  let _ : Algebra R (WeylAlgebra S (Fin n)) := Algebra.compHom (WeylAlgebra S (Fin n)) g
  let h₁ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra S (Fin n) :=
    { (weylMap g).comp φ.toRingHom with
      commutes' := fun r => by
        change weylMap g (φ (algebraMap R _ r)) = algebraMap S _ (g r)
        rw [φ.commutes, weylMap_algebraMap] }
  let h₂ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra S (Fin n) :=
    { (weylBaseChange g φ).toRingHom.comp (weylMap g) with
      commutes' := fun r => by
        change weylBaseChange g φ (weylMap g (algebraMap R _ r)) = algebraMap S _ (g r)
        rw [weylMap_algebraMap, (weylBaseChange g φ).commutes] }
  have heq : h₁ = h₂ := weyl_algHom_ext fun v => by
    change weylMap g (φ (WeylAlgebra.of R v)) = weylBaseChange g φ (weylMap g (WeylAlgebra.of R v))
    rw [weylMap_of, weylBaseChange, weylLift_of]
  exact congrArg (fun f => f a) heq

/-- Ordered product `∏_{i ∈ l} f i ^ e i`. -/
def listMonoProd {A : Type*} [Monoid A] {ι : Type*} (l : List ι) (f : ι → A) (e : ι → ℕ) : A :=
  l.foldr (fun i acc => f i ^ e i * acc) 1

lemma listMonoProd_nil {A : Type*} [Monoid A] {ι : Type*} (f : ι → A) (e : ι → ℕ) :
    listMonoProd [] f e = 1 := rfl

lemma listMonoProd_cons {A : Type*} [Monoid A] {ι : Type*} (i : ι) (t : List ι)
    (f : ι → A) (e : ι → ℕ) :
    listMonoProd (i :: t) f e = f i ^ e i * listMonoProd t f e := rfl

def monoProd {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A) (e : Fin n → ℕ) : A :=
  listMonoProd (List.finRange n) f e

lemma listMonoProd_zero {A : Type*} [Monoid A] {ι : Type*} (l : List ι) (f : ι → A) :
    listMonoProd l f (fun _ => 0) = 1 := by
  induction l with
  | nil => rfl
  | cons i t ih => rw [listMonoProd_cons, pow_zero, one_mul, ih]

lemma monoProd_zero {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A) :
    monoProd f (fun _ => 0) = 1 :=
  listMonoProd_zero _ f

lemma listMonoProd_commute_left {A : Type*} [Monoid A] {ι : Type*}
    (l : List ι) (f : ι → A) (e : ι → ℕ) {a : A}
    (h : ∀ i ∈ l, Commute a (f i)) :
    Commute a (listMonoProd l f e) := by
  induction l with
  | nil => exact Commute.one_right a
  | cons i t ih =>
    rw [listMonoProd_cons]
    exact Commute.mul_right ((h i List.mem_cons_self).pow_right (e i))
      (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

lemma monoProd_commute_left {A : Type*} [Monoid A] {n : ℕ}
    (f : Fin n → A) (e : Fin n → ℕ) {a : A}
    (h : ∀ i, Commute a (f i)) :
    Commute a (monoProd f e) :=
  listMonoProd_commute_left _ f e (fun i _ => h i)

lemma listMonoProd_add {A : Type*} [Monoid A] {ι : Type*}
    (l : List ι) (f : ι → A) (e₁ e₂ : ι → ℕ)
    (hcomm : ∀ i j, Commute (f i) (f j)) :
    listMonoProd l f (fun i => e₁ i + e₂ i) = listMonoProd l f e₁ * listMonoProd l f e₂ := by
  induction l with
  | nil => simp [listMonoProd_nil]
  | cons i t ih =>
    rw [listMonoProd_cons, listMonoProd_cons, listMonoProd_cons, ih, pow_add]
    have hc : Commute (f i ^ e₂ i) (listMonoProd t f e₁) :=
      listMonoProd_commute_left t f e₁ (fun j _ => (hcomm i j).pow_left (e₂ i))
    calc f i ^ e₁ i * f i ^ e₂ i * (listMonoProd t f e₁ * listMonoProd t f e₂)
        = f i ^ e₁ i * (f i ^ e₂ i * listMonoProd t f e₁) * listMonoProd t f e₂ := by simp [mul_assoc]
      _ = f i ^ e₁ i * (listMonoProd t f e₁ * f i ^ e₂ i) * listMonoProd t f e₂ := by rw [hc.eq]
      _ = f i ^ e₁ i * listMonoProd t f e₁ * (f i ^ e₂ i * listMonoProd t f e₂) := by simp [mul_assoc]

lemma monoProd_add {A : Type*} [Monoid A] {n : ℕ}
    (f : Fin n → A) (e₁ e₂ : Fin n → ℕ)
    (hcomm : ∀ i j, Commute (f i) (f j)) :
    monoProd f (fun i => e₁ i + e₂ i) = monoProd f e₁ * monoProd f e₂ :=
  listMonoProd_add _ f e₁ e₂ hcomm

lemma listMonoProd_eq_one_of_zero {A : Type*} [Monoid A] {ι : Type*}
    (l : List ι) (f : ι → A) (e : ι → ℕ) (h : ∀ i ∈ l, e i = 0) :
    listMonoProd l f e = 1 := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [listMonoProd_cons, h i List.mem_cons_self, pow_zero, one_mul,
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

lemma listMonoProd_single {A : Type*} [Monoid A] {ι : Type*} [DecidableEq ι]
    (l : List ι) (hl : l.Nodup) (f : ι → A) (i : ι) (hi : i ∈ l) (k : ℕ) :
    listMonoProd l f (fun j => if j = i then k else 0) = f i ^ k := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [listMonoProd_cons]
    by_cases hai : a = i
    · subst hai
      have hzero : listMonoProd t f (fun j => if j = a then k else 0) = 1 :=
        listMonoProd_eq_one_of_zero t f _ (fun j hj => if_neg (fun (hja : j = a) => hl.1 (hja ▸ hj)))
      rw [if_pos rfl, hzero, mul_one]
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [if_neg hai, pow_zero, one_mul, ih hl.2 hit]

lemma monoProd_single {A : Type*} [Monoid A] {n : ℕ}
    (f : Fin n → A) (i : Fin n) (k : ℕ) :
    monoProd f (fun j => if j = i then k else 0) = f i ^ k :=
  listMonoProd_single (List.finRange n) (List.nodup_finRange n) f i (List.mem_finRange i) k

lemma listMonoProd_map {A B : Type*} [Monoid A] [Monoid B] {ι : Type*}
    (l : List ι) (g : A →* B) (f : ι → A) (e : ι → ℕ) :
    g (listMonoProd l f e) = listMonoProd l (g ∘ f) e := by
  induction l with
  | nil => simp [listMonoProd_nil]
  | cons i t ih =>
    rw [listMonoProd_cons, listMonoProd_cons, map_mul, map_pow, ih]
    rfl

lemma monoProd_map {A B : Type*} [Monoid A] [Monoid B] {n : ℕ}
    (g : A →* B) (f : Fin n → A) (e : Fin n → ℕ) :
    g (monoProd f e) = monoProd (g ∘ f) e :=
  listMonoProd_map _ g f e

lemma monoProd_congr {A : Type*} [Monoid A] {n : ℕ}
    {f : Fin n → A} {e₁ e₂ : Fin n → ℕ} (h : ∀ i, e₁ i = e₂ i) :
    monoProd f e₁ = monoProd f e₂ := by
  congr 1; funext i; exact h i

lemma monoProd_mul_exp {A : Type*} [Monoid A] {n : ℕ}
    (f : Fin n → A) (e : Fin n → ℕ) (p : ℕ) :
    monoProd f (fun i => p * e i) = monoProd (fun i => f i ^ p) e := by
  unfold monoProd
  induction List.finRange n with
  | nil => rfl
  | cons i t ih => rw [listMonoProd_cons, listMonoProd_cons, pow_mul, ih]

lemma monoProd_split {A : Type*} [Monoid A] {n : ℕ}
    (f : Fin n → A) (e : Fin n → ℕ) (i : Fin n)
    (hcomm : ∀ j k, Commute (f j) (f k)) :
    monoProd f e = f i ^ e i * monoProd f (Function.update e i 0) := by
  have he : e = fun j => (if j = i then e i else 0) + Function.update e i 0 j := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  conv_lhs => rw [he]
  rw [monoProd_add f _ _ hcomm, monoProd_single]

/- ## Section 2: Commutator Identities and PBW Basis -/

lemma comm_pow_right {A : Type*} [Ring A] {a b : A} (h : a * b = b * a + 1) :
    ∀ k : ℕ, a * b ^ k = b ^ k * a + (k : A) * b ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := comm_pow_right h k
    cases k with
    | zero => simpa using h
    | succ m =>
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub] at ih
      change a * b ^ (m + 2) = b ^ (m + 2) * a + ((m + 2 : ℕ) : A) * b ^ (m + 1)
      calc a * b ^ (m + 2)
          = (a * b) * b ^ (m + 1) := by rw [pow_succ', mul_assoc]
        _ = (b * a + 1) * b ^ (m + 1) := by rw [h]
        _ = b * (a * b ^ (m + 1)) + b ^ (m + 1) := by rw [add_mul, one_mul, mul_assoc]
        _ = b * (b ^ (m + 1) * a + ((m + 1 : ℕ) : A) * b ^ m) + b ^ (m + 1) := by rw [ih]
        _ = b * b ^ (m + 1) * a + ((m + 1 : ℕ) : A) * (b * b ^ m) + b ^ (m + 1) := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, (Nat.cast_comm (m + 1) b).symm, mul_assoc, mul_assoc]
        _ = b ^ (m + 2) * a + ((m + 1 : ℕ) : A) * b ^ (m + 1) + b ^ (m + 1) := by
            rw [← pow_succ', ← pow_succ']
        _ = b ^ (m + 2) * a + ((m + 2 : ℕ) : A) * b ^ (m + 1) := by
            rw [add_assoc, Nat.cast_succ (m + 1), add_mul, one_mul]

lemma comm_pow_left {A : Type*} [Ring A] {a b : A} (h : a * b = b * a + 1) :
    ∀ k : ℕ, a ^ k * b = b * a ^ k + (k : A) * a ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := comm_pow_left h k
    cases k with
    | zero => simpa using h
    | succ m =>
      have hsub : m + 1 - 1 = m := rfl
      rw [hsub] at ih
      change a ^ (m + 2) * b = b * a ^ (m + 2) + ((m + 2 : ℕ) : A) * a ^ (m + 1)
      calc a ^ (m + 2) * b
          = a ^ (m + 1) * (a * b) := by rw [pow_succ, mul_assoc]
        _ = a ^ (m + 1) * (b * a + 1) := by rw [h]
        _ = (a ^ (m + 1) * b) * a + a ^ (m + 1) := by rw [mul_add, mul_one, mul_assoc]
        _ = (b * a ^ (m + 1) + ((m + 1 : ℕ) : A) * a ^ m) * a + a ^ (m + 1) := by rw [ih]
        _ = b * a ^ (m + 2) + ((m + 1 : ℕ) : A) * a ^ (m + 1) + a ^ (m + 1) := by
            rw [add_mul, mul_assoc, mul_assoc, ← pow_succ, ← pow_succ]
        _ = b * a ^ (m + 2) + ((m + 2 : ℕ) : A) * a ^ (m + 1) := by
            rw [add_assoc, Nat.cast_succ (m + 1), add_mul, one_mul]

/-- Ordered PBW monomial `y^b * x^a` in `WeylAlgebra R (Fin n)`. -/
noncomputable def pbwMonomial (R : Type*) [CommRing R] {n : ℕ}
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) : WeylAlgebra R (Fin n) :=
  monoProd (yGen R) (fun i => μ (Sum.inr i)) * monoProd (xGen R) (fun i => μ (Sum.inl i))

lemma pbwMonomial_zero (R : Type*) [CommRing R] {n : ℕ} :
    pbwMonomial R (0 : (Fin n ⊕ Fin n) →₀ ℕ) = 1 := by
  simp [pbwMonomial, monoProd_zero]

lemma weylMap_pbwMonomial {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    weylMap g (pbwMonomial R μ) = pbwMonomial S μ := by
  simp only [pbwMonomial, map_mul]
  congr 1
  · change (weylMap g).toMonoidHom (monoProd (yGen R) _) = _
    rw [monoProd_map]
    congr 1; funext i; exact weylMap_of g (Sum.inr i)
  · change (weylMap g).toMonoidHom (monoProd (xGen R) _) = _
    rw [monoProd_map]
    congr 1; funext i; exact weylMap_of g (Sum.inl i)

lemma yGen_mul_pbwMonomial (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    yGen R i * pbwMonomial R μ = pbwMonomial R (μ + Finsupp.single (Sum.inr i) 1) := by
  unfold pbwMonomial
  rw [← mul_assoc]
  congr 1
  · have h1 : yGen R i = monoProd (yGen R) (fun j => if j = i then 1 else 0) := by
      rw [monoProd_single, pow_one]
    rw [h1, ← monoProd_add (yGen R) _ _ (fun j k => WeylAlgebra.of_inr_mul_comm R j k)]
    apply monoProd_congr
    intro j
    by_cases hj : j = i
    · subst hj; simp [add_comm]
    · simp [hj]
  · apply monoProd_congr
    intro j
    simp

lemma pbwMonomial_mul_xGen (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    pbwMonomial R μ * xGen R i = pbwMonomial R (μ + Finsupp.single (Sum.inl i) 1) := by
  unfold pbwMonomial
  rw [mul_assoc]
  congr 1
  · apply monoProd_congr
    intro j
    simp
  · have h1 : xGen R i = monoProd (xGen R) (fun j => if j = i then 1 else 0) := by
      rw [monoProd_single, pow_one]
    rw [h1, ← monoProd_add (xGen R) _ _ (fun j k => WeylAlgebra.of_inl_mul_comm R j k)]
    apply monoProd_congr
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

lemma xGen_mul_monoProd_y (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (e : Fin n → ℕ) :
    xGen R i * monoProd (yGen R) e =
      monoProd (yGen R) e * xGen R i +
        (e i : R) • monoProd (yGen R) (Function.update e i (e i - 1)) := by
  have hcomm_y : ∀ j k : Fin n, Commute (yGen R j) (yGen R k) :=
    fun j k => WeylAlgebra.of_inr_mul_comm R j k
  have hsplit := monoProd_split (yGen R) e i hcomm_y
  have hrest_comm : Commute (xGen R i) (monoProd (yGen R) (Function.update e i 0)) := by
    unfold monoProd
    induction List.finRange n with
    | nil => exact Commute.one_right _
    | cons j t ih =>
      rw [listMonoProd_cons]
      refine Commute.mul_right ?_ ih
      by_cases hji : j = i
      · subst hji; simp [Commute.one_right]
      · exact Commute.pow_right (WeylAlgebra.of_inl_mul_of_inr_of_ne R (Ne.symm hji)) _
  have hsplit2 : monoProd (yGen R) (Function.update e i (e i - 1)) =
      yGen R i ^ (e i - 1) * monoProd (yGen R) (Function.update e i 0) := by
    have := monoProd_split (yGen R) (Function.update e i (e i - 1)) i hcomm_y
    simpa [Function.update_idem] using this
  rw [hsplit, ← mul_assoc, comm_pow_right (WeylAlgebra.of_inl_mul_of_inr_self R i) (e i),
    add_mul, mul_assoc, hrest_comm.eq, ← mul_assoc, hsplit2, mul_assoc, Algebra.smul_def,
    map_natCast, mul_assoc]

lemma monoProd_x_mul_yGen (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (e : Fin n → ℕ) :
    monoProd (xGen R) e * yGen R i =
      yGen R i * monoProd (xGen R) e +
        (e i : R) • monoProd (xGen R) (Function.update e i (e i - 1)) := by
  have hcomm_x : ∀ j k : Fin n, Commute (xGen R j) (xGen R k) :=
    fun j k => WeylAlgebra.of_inl_mul_comm R j k
  have hsplit := monoProd_split (xGen R) e i hcomm_x
  have hrest_comm : Commute (monoProd (xGen R) (Function.update e i 0)) (yGen R i) := by
    symm
    unfold monoProd
    induction List.finRange n with
    | nil => exact Commute.one_right _
    | cons j t ih =>
      rw [listMonoProd_cons]
      refine Commute.mul_right ?_ ih
      by_cases hji : j = i
      · subst hji; simp [Commute.one_right]
      · exact Commute.pow_right (WeylAlgebra.of_inl_mul_of_inr_of_ne R hji).symm _
  have hsplit2 : monoProd (xGen R) (Function.update e i (e i - 1)) =
      xGen R i ^ (e i - 1) * monoProd (xGen R) (Function.update e i 0) := by
    have := monoProd_split (xGen R) (Function.update e i (e i - 1)) i hcomm_x
    simpa [Function.update_idem] using this
  rw [hsplit, mul_assoc, hrest_comm.eq, ← mul_assoc,
    comm_pow_left (WeylAlgebra.of_inl_mul_of_inr_self R i) (e i),
    add_mul, mul_assoc, hsplit2, mul_assoc, Algebra.smul_def, map_natCast]

lemma xGen_mul_pbwMonomial (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    xGen R i * pbwMonomial R μ =
      pbwMonomial R (μ + Finsupp.single (Sum.inl i) 1) +
        (μ (Sum.inr i) : R) • pbwMonomial R (μ - Finsupp.single (Sum.inr i) 1) := by
  unfold pbwMonomial
  rw [← mul_assoc, xGen_mul_monoProd_y, add_mul, smul_mul_assoc, mul_assoc]
  congr 1
  · have hcomm : Commute (xGen R i) (monoProd (xGen R) (fun j => μ (Sum.inl j))) :=
      monoProd_commute_left _ _ (fun j => WeylAlgebra.of_inl_mul_comm R i j)
    rw [hcomm.eq, ← mul_assoc]
    exact pbwMonomial_mul_xGen R i μ
  · congr 1
    congr 1
    · apply monoProd_congr
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · apply monoProd_congr
      intro j
      simp

lemma pbwMonomial_mul_yGen (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    pbwMonomial R μ * yGen R i =
      pbwMonomial R (μ + Finsupp.single (Sum.inr i) 1) +
        (μ (Sum.inl i) : R) • pbwMonomial R (μ - Finsupp.single (Sum.inl i) 1) := by
  unfold pbwMonomial
  rw [mul_assoc, monoProd_x_mul_yGen, mul_add, mul_smul_comm, ← mul_assoc]
  congr 1
  · have hcomm : Commute (monoProd (yGen R) (fun j => μ (Sum.inr j))) (yGen R i) :=
      (monoProd_commute_left _ _ (fun j => WeylAlgebra.of_inr_mul_comm R i j)).symm
    rw [hcomm.eq, mul_assoc]
    exact yGen_mul_pbwMonomial R i μ
  · congr 1
    congr 1
    · apply monoProd_congr
      intro j
      simp
    · apply monoProd_congr
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]

lemma xGen_comm_pbwMonomial (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    xGen R i * pbwMonomial R μ - pbwMonomial R μ * xGen R i =
      (μ (Sum.inr i) : R) • pbwMonomial R (μ - Finsupp.single (Sum.inr i) 1) := by
  rw [xGen_mul_pbwMonomial, pbwMonomial_mul_xGen, add_sub_cancel_left]

lemma pbwMonomial_comm_yGen (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    pbwMonomial R μ * yGen R i - yGen R i * pbwMonomial R μ =
      (μ (Sum.inl i) : R) • pbwMonomial R (μ - Finsupp.single (Sum.inl i) 1) := by
  rw [pbwMonomial_mul_yGen, yGen_mul_pbwMonomial, add_sub_cancel_left]

/- ### Faithful Representation for PBW Linear Independence -/

lemma pderiv_comm_apply {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (v w : σ) (f : MvPolynomial σ R) :
    pderiv v (pderiv w f) = pderiv w (pderiv v f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    simp only [pderiv_monomial]
    by_cases hvw : v = w
    · subst hvw; rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hvw,
        Finsupp.single_eq_of_ne (Ne.symm hvw), Nat.sub_zero]
      have hsub : μ - Finsupp.single w 1 - Finsupp.single v 1 =
          μ - Finsupp.single v 1 - Finsupp.single w 1 := by
        ext u; simp [Nat.sub_right_comm]
      rw [hsub]
      congr 1
      ring
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- Faithful representation of `WeylAlgebra R (Fin n)` on `MvPolynomial (Fin n ⊕ Fin n) R`:
`y i ↦ mul Y_i`, `x i ↦ mul X_i + ∂/∂Y_i`. -/
noncomputable def pbwRep (R : Type*) [CommRing R] {n : ℕ} :
    WeylAlgebra R (Fin n) →ₐ[R] Module.End R (MvPolynomial (Fin n ⊕ Fin n) R) :=
  weylLift
    (Sum.elim
      (fun i => LinearMap.mulLeft R (X (Sum.inl i)) + (pderiv (Sum.inr i)).toLinearMap)
      (fun i => LinearMap.mulLeft R (X (Sum.inr i))))
    (fun i j => by
      apply LinearMap.ext
      intro f
      simp only [Sum.elim_inl, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_add, Derivation.leibniz,
        pderiv_X_of_ne (show (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr i by simp),
        pderiv_X_of_ne (show (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j by simp),
        smul_eq_mul, mul_zero, add_zero]
      rw [pderiv_comm_apply]
      ring)
    (fun i j => by
      apply LinearMap.ext
      intro f
      simp only [Sum.elim_inr, Module.End.mul_apply, LinearMap.mulLeft_apply]
      ring)
    (fun {i j} hij => by
      apply LinearMap.ext
      intro f
      have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := by
        intro h; exact hij (Sum.inr.inj h).symm
      simp only [Sum.elim_inl, Sum.elim_inr, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz,
        pderiv_X_of_ne hne, smul_eq_mul, mul_zero, add_zero]
      ring)
    (fun i => by
      apply LinearMap.ext
      intro f
      simp only [Sum.elim_inl, Sum.elim_inr, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Module.End.one_apply,
        Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one]
      ring)

/-- `toPoly a := pbwRep a 1`. -/
noncomputable def toPoly (R : Type*) [CommRing R] {n : ℕ} :
    WeylAlgebra R (Fin n) →ₗ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
  { toFun := fun a => pbwRep R a 1
    map_add' := fun a b => by simp
    map_smul' := fun r a => by simp }

/-- `fromPoly f := ∑ μ, coeff μ f • pbwMonomial R μ`. -/
noncomputable def fromPoly (R : Type*) [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n) R →ₗ[R] WeylAlgebra R (Fin n) :=
  (MvPolynomial.basisMonomials (Fin n ⊕ Fin n) R).constr R (pbwMonomial R)

lemma fromPoly_monomial (R : Type*) [CommRing R] {n : ℕ}
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) (c : R) :
    fromPoly R (monomial μ c) = c • pbwMonomial R μ := by
  have h1 : monomial μ c = c • (MvPolynomial.basisMonomials (Fin n ⊕ Fin n) R μ) := by
    change monomial μ c = c • monomial μ 1
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, fromPoly, Module.Basis.constr_basis]

lemma pderiv_pow_eq_zero {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (v : σ) (g : MvPolynomial σ R) (hg : pderiv v g = 0) :
    ∀ k : ℕ, pderiv v (g ^ k) = 0
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', Derivation.leibniz, hg, pderiv_pow_eq_zero v g hg k]
    simp

lemma pbwRep_monoProd_x_apply (R : Type*) [CommRing R] {n : ℕ}
    (e : Fin n → ℕ) (f : MvPolynomial (Fin n ⊕ Fin n) R)
    (hf : ∀ i : Fin n, pderiv (Sum.inr i) f = 0) :
    pbwRep R (monoProd (xGen R) e) f =
      monoProd (fun i => (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R)) e * f := by
  unfold monoProd
  induction List.finRange n with
  | nil => simp [listMonoProd_nil]
  | cons i t ih =>
    rw [listMonoProd_cons, listMonoProd_cons, map_mul, map_pow, Module.End.mul_apply, ih, mul_assoc]
    have hpow : ∀ k : ℕ, ∀ g : MvPolynomial (Fin n ⊕ Fin n) R,
        pderiv (Sum.inr i) g = 0 →
        (pbwRep R (xGen R i) ^ k) g = X (Sum.inl i) ^ k * g := by
      intro k
      induction k with
      | zero => intro g _; simp
      | succ k ihk =>
        intro g hg
        rw [pow_succ', Module.End.mul_apply, ihk g hg, pow_succ']
        have hxi : pbwRep R (xGen R i) =
            LinearMap.mulLeft R (X (Sum.inl i)) + (pderiv (Sum.inr i)).toLinearMap := by
          simp [pbwRep, xGen]
        rw [hxi, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
          Derivation.leibniz,
          pderiv_pow_eq_zero (Sum.inr i) (X (Sum.inl i))
            (pderiv_X_of_ne (show (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr i by simp))]
        simp [hg, mul_assoc]
    apply hpow
    have hpt : ∀ (l : List (Fin n)) (g : MvPolynomial (Fin n ⊕ Fin n) R),
        pderiv (Sum.inr i) g = 0 →
        pderiv (Sum.inr i) (listMonoProd l (fun j => X (Sum.inl j)) e * g) = 0 := by
      intro l
      induction l with
      | nil => intro g hg; simpa [listMonoProd_nil] using hg
      | cons j s ihs =>
        intro g hg
        rw [listMonoProd_cons, mul_assoc, Derivation.leibniz,
          pderiv_pow_eq_zero (Sum.inr i) (X (Sum.inl j))
            (pderiv_X_of_ne (show (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr i by simp)),
          ihs g hg]
        simp
    exact hpt t f (hf i)

lemma pbwRep_monoProd_y_apply (R : Type*) [CommRing R] {n : ℕ}
    (e : Fin n → ℕ) (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    pbwRep R (monoProd (yGen R) e) f =
      monoProd (fun i => (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) R)) e * f := by
  unfold monoProd
  induction List.finRange n with
  | nil => simp [listMonoProd_nil]
  | cons i t ih =>
    rw [listMonoProd_cons, listMonoProd_cons, map_mul, map_pow, Module.End.mul_apply, ih, mul_assoc]
    have hpow : ∀ k : ℕ, ∀ g : MvPolynomial (Fin n ⊕ Fin n) R,
        (pbwRep R (yGen R i) ^ k) g = X (Sum.inr i) ^ k * g := by
      intro k
      induction k with
      | zero => intro g; simp
      | succ k ihk =>
        intro g
        rw [pow_succ', Module.End.mul_apply, ihk g, pow_succ']
        have hyi : pbwRep R (yGen R i) = LinearMap.mulLeft R (X (Sum.inr i)) := by
          simp [pbwRep, yGen]
        rw [hyi, LinearMap.mulLeft_apply, mul_assoc]
    exact hpow _ _

lemma finRange_map_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (g : Fin n → M) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  have hms : ((List.finRange n : List (Fin n)) : Multiset (Fin n)) = Finset.univ.val := by
    rw [Multiset.ext]
    intro i
    rw [Multiset.coe_count, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i),
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)]
  rw [hms]
  rfl

lemma monoProd_X_eq_monomial (R : Type*) [CommRing R] {n : ℕ}
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    monoProd (fun i => (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) R)) (fun i => μ (Sum.inr i)) *
      monoProd (fun i => (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R)) (fun i => μ (Sum.inl i)) =
      monomial μ 1 := by
  have hpart : ∀ (ι : Fin n → Fin n ⊕ Fin n) (e : Fin n → ℕ),
      monoProd (fun i => (X (ι i) : MvPolynomial (Fin n ⊕ Fin n) R)) e =
        monomial (∑ i : Fin n, Finsupp.single (ι i) (e i)) 1 := by
    intro ι e
    unfold monoProd
    have hfold : ∀ l : List (Fin n),
        listMonoProd l (fun i => (X (ι i) : MvPolynomial (Fin n ⊕ Fin n) R)) e =
          monomial ((l.map (fun i => Finsupp.single (ι i) (e i))).sum) 1 := by
      intro l
      induction l with
      | nil => simp [listMonoProd_nil, monomial_zero']
      | cons i t ih =>
        rw [listMonoProd_cons, ih, List.map_cons, List.sum_cons, X_pow_eq_monomial,
          monomial_mul, mul_one]
    rw [hfold, finRange_map_sum]
  rw [hpart Sum.inr, hpart Sum.inl, monomial_mul, mul_one]
  apply congrArg (fun m => monomial m (1 : R))
  ext v
  rcases v with i | i
  · simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply]

lemma toPoly_pbwMonomial (R : Type*) [CommRing R] {n : ℕ}
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    toPoly R (pbwMonomial R μ) = monomial μ 1 := by
  change pbwRep R (monoProd (yGen R) _ * monoProd (xGen R) _) 1 = _
  rw [map_mul, Module.End.mul_apply, pbwRep_monoProd_x_apply R _ 1 (fun i => by simp),
    mul_one, pbwRep_monoProd_y_apply, monoProd_X_eq_monomial]

lemma toPoly_fromPoly (R : Type*) [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    toPoly R (fromPoly R f) = f := by
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [fromPoly_monomial, map_smul, toPoly_pbwMonomial, smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]

lemma fromPoly_surjective (R : Type*) [CommRing R] {n : ℕ} :
    Function.Surjective (fromPoly R (n := n)) := by
  let S : Submodule R (WeylAlgebra R (Fin n)) := LinearMap.range (fromPoly R)
  have hmem_mon : ∀ μ, pbwMonomial R μ ∈ S := fun μ =>
    ⟨monomial μ 1, by rw [fromPoly_monomial, one_smul]⟩
  have h1 : (1 : WeylAlgebra R (Fin n)) ∈ S := by
    rw [← pbwMonomial_zero R]; exact hmem_mon 0
  have hmul_y : ∀ i, ∀ b ∈ S, yGen R i * b ∈ S := by
    intro i b hb
    rcases hb with ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on' with
    | monomial μ c =>
      rw [fromPoly_monomial, mul_smul_comm, yGen_mul_pbwMonomial]
      exact S.smul_mem c (hmem_mon _)
    | add p q hp hq =>
      rw [map_add, mul_add]
      exact S.add_mem hp hq
  have hmul_x : ∀ i, ∀ b ∈ S, xGen R i * b ∈ S := by
    intro i b hb
    rcases hb with ⟨f, rfl⟩
    induction f using MvPolynomial.induction_on' with
    | monomial μ c =>
      rw [fromPoly_monomial, mul_smul_comm, xGen_mul_pbwMonomial]
      exact S.smul_mem c (S.add_mem (hmem_mon _) (S.smul_mem _ (hmem_mon _)))
    | add p q hp hq =>
      rw [map_add, mul_add]
      exact S.add_mem hp hq
  let T : Subalgebra R (WeylAlgebra R (Fin n)) :=
    { carrier := { a | ∀ b ∈ S, a * b ∈ S }
      mul_mem' := fun ha hb b hbs => by rw [mul_assoc]; exact ha _ (hb b hbs)
      one_mem' := fun b hbs => by simpa using hbs
      add_mem' := fun ha hb b hbs => by rw [add_mul]; exact S.add_mem (ha b hbs) (hb b hbs)
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun r b hbs => by rw [← Algebra.smul_def]; exact S.smul_mem r hbs }
  let gT : WeylAlgebra R (Fin n) →ₐ[R] T :=
    weylLift (fun v => (⟨WeylAlgebra.of R v, by
      cases v with
      | inl i => exact hmul_x i
      | inr i => exact hmul_y i⟩ : T))
    (fun i j => Subtype.ext (WeylAlgebra.of_inl_mul_comm R i j))
    (fun i j => Subtype.ext (WeylAlgebra.of_inr_mul_comm R i j))
    (fun hij => Subtype.ext (WeylAlgebra.of_inl_mul_of_inr_of_ne R hij))
    (fun i => Subtype.ext (WeylAlgebra.of_inl_mul_of_inr_self R i))
  have hid : T.val.comp gT = AlgHom.id R _ := by
    apply weyl_algHom_ext
    intro v
    simp [gT]
  intro a
  have ha_eq : (gT a : WeylAlgebra R (Fin n)) = a := congrArg (fun f => f a) hid
  have haT : a ∈ T := ha_eq ▸ (gT a).2
  have haS : a ∈ S := by simpa using haT 1 h1
  exact haS

/-- PBW linear equivalence `WeylAlgebra R (Fin n) ≃ₗ[R] MvPolynomial (Fin n ⊕ Fin n) R`. -/
noncomputable def pbwEquiv (R : Type*) [CommRing R] {n : ℕ} :
    WeylAlgebra R (Fin n) ≃ₗ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
  LinearEquiv.ofLinearMap (toPoly R) (fromPoly R)
    (LinearMap.ext fun f => toPoly_fromPoly R f)
    (LinearMap.ext fun a => by
      obtain ⟨f, rfl⟩ := fromPoly_surjective R a
      change fromPoly R (toPoly R (fromPoly R f)) = fromPoly R f
      rw [toPoly_fromPoly])

lemma pbwEquiv_pbwMonomial (R : Type*) [CommRing R] {n : ℕ}
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    pbwEquiv R (pbwMonomial R μ) = monomial μ 1 :=
  toPoly_pbwMonomial R μ

lemma pbwEquiv_symm_monomial (R : Type*) [CommRing R] {n : ℕ}
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) (c : R) :
    (pbwEquiv R).symm (monomial μ c) = c • pbwMonomial R μ :=
  fromPoly_monomial R μ c

lemma pbwEquiv_one (R : Type*) [CommRing R] {n : ℕ} :
    pbwEquiv R (1 : WeylAlgebra R (Fin n)) = 1 := by
  rw [← pbwMonomial_zero R, pbwEquiv_pbwMonomial, monomial_zero', map_one]

lemma pbwEquiv_algebraMap (R : Type*) [CommRing R] {n : ℕ} (c : R) :
    pbwEquiv R (algebraMap R (WeylAlgebra R (Fin n)) c) = C c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pbwEquiv_one, Algebra.smul_def, mul_one]
  rfl

lemma pbwEquiv_weylMap {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (a : WeylAlgebra R (Fin n)) :
    pbwEquiv S (weylMap g a) = MvPolynomial.map g (pbwEquiv R a) := by
  obtain ⟨f, rfl⟩ := (pbwEquiv R).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [pbwEquiv_symm_monomial, weylMap_smul, weylMap_pbwMonomial, map_smul,
      pbwEquiv_pbwMonomial, map_monomial, smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]

lemma weylMap_injective {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    {g : R →+* S} (hg : Function.Injective g) :
    Function.Injective (weylMap g (n := n)) := by
  intro a b hab
  apply (pbwEquiv R).injective
  apply MvPolynomial.map_injective g hg
  rw [← pbwEquiv_weylMap, ← pbwEquiv_weylMap, hab]

lemma pbwEquiv_comm_xGen (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (a : WeylAlgebra R (Fin n)) :
    pbwEquiv R (xGen R i * a - a * xGen R i) = pderiv (Sum.inr i) (pbwEquiv R a) := by
  obtain ⟨f, rfl⟩ := (pbwEquiv R).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [pbwEquiv_symm_monomial, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      xGen_comm_pbwMonomial, map_smul, map_smul, pbwEquiv_pbwMonomial,
      pderiv_monomial, smul_monomial, smul_monomial, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  | add p q hp hq =>
    have hsub : xGen R i * ((pbwEquiv R).symm p + (pbwEquiv R).symm q) -
        ((pbwEquiv R).symm p + (pbwEquiv R).symm q) * xGen R i =
        (xGen R i * (pbwEquiv R).symm p - (pbwEquiv R).symm p * xGen R i) +
        (xGen R i * (pbwEquiv R).symm q - (pbwEquiv R).symm q * xGen R i) := by
      noncomm_ring
    rw [map_add, hsub, map_add, map_add, hp, hq]

lemma pbwEquiv_comm_yGen (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (a : WeylAlgebra R (Fin n)) :
    pbwEquiv R (a * yGen R i - yGen R i * a) = pderiv (Sum.inl i) (pbwEquiv R a) := by
  obtain ⟨f, rfl⟩ := (pbwEquiv R).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [pbwEquiv_symm_monomial, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      pbwMonomial_comm_yGen, map_smul, map_smul, pbwEquiv_pbwMonomial,
      pderiv_monomial, smul_monomial, smul_monomial, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  | add p q hp hq =>
    have hsub : ((pbwEquiv R).symm p + (pbwEquiv R).symm q) * yGen R i -
        yGen R i * ((pbwEquiv R).symm p + (pbwEquiv R).symm q) =
        ((pbwEquiv R).symm p * yGen R i - yGen R i * (pbwEquiv R).symm p) +
        ((pbwEquiv R).symm q * yGen R i - yGen R i * (pbwEquiv R).symm q) := by
      noncomm_ring
    rw [map_add, hsub, map_add, map_add, hp, hq]

/- ## Section 3: Bernstein Degree Filtration and Top-Degree Multiplication -/

/-- Total degree of an element of `WeylAlgebra R (Fin n)` via its PBW polynomial. -/
noncomputable def weylDeg {R : Type*} [CommRing R] {n : ℕ} (a : WeylAlgebra R (Fin n)) : ℕ :=
  (pbwEquiv R a).totalDegree

lemma weylDeg_zero {R : Type*} [CommRing R] {n : ℕ} :
    weylDeg (0 : WeylAlgebra R (Fin n)) = 0 := by
  simp [weylDeg]

lemma weylDeg_add_le {R : Type*} [CommRing R] {n : ℕ} (a b : WeylAlgebra R (Fin n)) :
    weylDeg (a + b) ≤ max (weylDeg a) (weylDeg b) := by
  simp only [weylDeg, map_add]
  exact totalDegree_add _ _

lemma weylDeg_smul_le {R : Type*} [CommRing R] {n : ℕ} (r : R) (a : WeylAlgebra R (Fin n)) :
    weylDeg (r • a) ≤ weylDeg a := by
  simp only [weylDeg, map_smul]
  exact totalDegree_smul_le r _

lemma pbwEquiv_yGen_mul (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (a : WeylAlgebra R (Fin n)) :
    pbwEquiv R (yGen R i * a) = X (Sum.inr i) * pbwEquiv R a := by
  obtain ⟨f, rfl⟩ := (pbwEquiv R).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [pbwEquiv_symm_monomial, mul_smul_comm, yGen_mul_pbwMonomial, map_smul,
      pbwEquiv_pbwMonomial, X, monomial_mul, one_mul, add_comm (Finsupp.single _ 1),
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq =>
    rw [map_add, mul_add, map_add, mul_add, hp, hq]

lemma pbwEquiv_xGen_mul (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (a : WeylAlgebra R (Fin n)) :
    pbwEquiv R (xGen R i * a) = X (Sum.inl i) * pbwEquiv R a + pderiv (Sum.inr i) (pbwEquiv R a) := by
  obtain ⟨f, rfl⟩ := (pbwEquiv R).symm.surjective a
  rw [LinearEquiv.apply_symm_apply]
  induction f using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [pbwEquiv_symm_monomial, mul_smul_comm, xGen_mul_pbwMonomial, map_smul, map_add, map_smul,
      pbwEquiv_pbwMonomial, pbwEquiv_pbwMonomial, X, monomial_mul, one_mul,
      add_comm (Finsupp.single _ 1), pderiv_monomial, smul_add, smul_monomial, smul_monomial,
      smul_monomial, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm]
  | add p q hp hq =>
    rw [map_add, mul_add, map_add, mul_add, map_add, hp, hq]
    ring

lemma totalDegree_pderiv_lt_of_ne_zero {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (v : σ) (f : MvPolynomial σ R) (hf : pderiv v f ≠ 0) :
    (pderiv v f).totalDegree < f.totalDegree := by
  rw [totalDegree]
  rw [Finset.sup_lt_iff]
  · intro μ hμ
    rw [mem_support_iff, coeff_pderiv] at hμ
    have hne : coeff (μ + Finsupp.single v 1) f ≠ 0 := by
      intro h0; simp [h0] at hμ
    have hmem : μ + Finsupp.single v 1 ∈ f.support := mem_support_iff.mpr hne
    have hle : (μ + Finsupp.single v 1).sum (fun _ k => k) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) hmem
    have hsum : (μ + Finsupp.single v 1).sum (fun _ k => k) = μ.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  · have hne_supp : (pderiv v f).support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨μ, hμ⟩ := hne_supp
    rw [mem_support_iff, coeff_pderiv] at hμ
    have hne : coeff (μ + Finsupp.single v 1) f ≠ 0 := by
      intro h0; simp [h0] at hμ
    have hmem : μ + Finsupp.single v 1 ∈ f.support := mem_support_iff.mpr hne
    have hle : (μ + Finsupp.single v 1).sum (fun _ k => k) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) hmem
    have hsum : (μ + Finsupp.single v 1).sum (fun _ k => k) = μ.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    change 0 < f.totalDegree
    omega

lemma totalDegree_pderiv_le {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (v : σ) (f : MvPolynomial σ R) :
    (pderiv v f).totalDegree + 1 ≤ f.totalDegree ∨ pderiv v f = 0 := by
  by_cases h : pderiv v f = 0
  · exact Or.inr h
  · exact Or.inl (totalDegree_pderiv_lt_of_ne_zero v f h)

lemma homogeneousComponent_eq_zero_of_totalDegree_lt {R : Type*} [CommRing R] {σ : Type*}
    {d : ℕ} {f : MvPolynomial σ R} (h : f.totalDegree < d) :
    homogeneousComponent d f = 0 := by
  ext μ
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hdeg
  · by_contra hne
    have hle : μ.sum (fun _ k => k) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) (mem_support_iff.mpr hne)
    change μ.sum (fun _ k => k) = d at hdeg
    omega
  · rfl

lemma coeff_X_mul_eq {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (v : σ) (f : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    coeff μ (X v * f) = if μ v = 0 then 0 else coeff (μ - Finsupp.single v 1) f := by
  by_cases hv : μ v = 0
  · rw [if_pos hv]
    rw [X, coeff_monomial_mul']
    split_ifs with hle
    · have := hle v
      simp [hv] at this
    · rfl
  · rw [if_neg hv]
    have hpos : 0 < μ v := Nat.pos_of_ne_zero hv
    have heq : μ = Finsupp.single v 1 + (μ - Finsupp.single v 1) := by
      ext u
      by_cases hu : u = v
      · subst hu; simp [Nat.add_sub_of_le hpos]
      · simp [hu]
    conv_lhs => rw [heq]
    rw [coeff_X_mul]

lemma homogeneousComponent_X_mul {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (v : σ) (d : ℕ) (f : MvPolynomial σ R) :
    homogeneousComponent (d + 1) (X v * f) = X v * homogeneousComponent d f := by
  ext μ
  rw [coeff_homogeneousComponent, coeff_X_mul_eq, coeff_X_mul_eq]
  by_cases hv : μ v = 0
  · simp [hv]
  · simp only [hv, ite_false, coeff_homogeneousComponent]
    have hpos : 0 < μ v := Nat.pos_of_ne_zero hv
    have hsum : Finsupp.degree μ = Finsupp.degree (μ - Finsupp.single v 1) + 1 := by
      have heq : μ = (μ - Finsupp.single v 1) + Finsupp.single v 1 := by
        ext u
        by_cases hu : u = v
        · subst hu; simp [Nat.sub_add_cancel hpos]
        · simp [hu]
      conv_lhs => rw [heq]
      change ((μ - Finsupp.single v 1) + Finsupp.single v 1).sum (fun _ k => k) =
        (μ - Finsupp.single v 1).sum (fun _ k => k) + 1
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [hsum]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl

lemma pbwEquiv_mul_deg_and_top {R : Type*} [CommRing R] {n : ℕ}
    (d₁ d₂ : ℕ) (a b : WeylAlgebra R (Fin n))
    (ha : weylDeg a ≤ d₁) (hb : weylDeg b ≤ d₂) :
    weylDeg (a * b) ≤ d₁ + d₂ ∧
    homogeneousComponent (d₁ + d₂) (pbwEquiv R (a * b)) =
      homogeneousComponent d₁ (pbwEquiv R a) * homogeneousComponent d₂ (pbwEquiv R b) := by
  have hmul_x_gen : ∀ (i : Fin n) (c : WeylAlgebra R (Fin n)) (dc : ℕ),
      weylDeg c ≤ dc →
      weylDeg (xGen R i * c) ≤ dc + 1 ∧
      homogeneousComponent (dc + 1) (pbwEquiv R (xGen R i * c)) =
        X (Sum.inl i) * homogeneousComponent dc (pbwEquiv R c) := by
    intro i c dc hdc
    have hdeg_p : (pderiv (Sum.inr i) (pbwEquiv R c)).totalDegree ≤ dc := by
      rcases totalDegree_pderiv_le (Sum.inr i) (pbwEquiv R c) with hlt | h0
      · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans hlt hdc)
      · simp [h0]
    have hlt_p : (pderiv (Sum.inr i) (pbwEquiv R c)).totalDegree < dc + 1 := by omega
    constructor
    · unfold weylDeg
      rw [pbwEquiv_xGen_mul]
      refine le_trans (totalDegree_add _ _) (max_le ?_ (le_trans hdeg_p (Nat.le_succ _)))
      refine le_trans (totalDegree_mul _ _) ?_
      have hxle : (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree ≤ 1 := by
        rw [X]
        exact le_trans (totalDegree_monomial_le _ _) (by simp)
      change (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree + weylDeg c ≤ dc + 1
      omega
    · rw [pbwEquiv_xGen_mul, map_add, homogeneousComponent_X_mul,
        homogeneousComponent_eq_zero_of_totalDegree_lt hlt_p, add_zero]
  have hmul_y_gen : ∀ (i : Fin n) (c : WeylAlgebra R (Fin n)) (dc : ℕ),
      weylDeg c ≤ dc →
      weylDeg (yGen R i * c) ≤ dc + 1 ∧
      homogeneousComponent (dc + 1) (pbwEquiv R (yGen R i * c)) =
        X (Sum.inr i) * homogeneousComponent dc (pbwEquiv R c) := by
    intro i c dc hdc
    constructor
    · unfold weylDeg
      rw [pbwEquiv_yGen_mul]
      refine le_trans (totalDegree_mul _ _) ?_
      have hyle : (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree ≤ 1 := by
        rw [X]
        exact le_trans (totalDegree_monomial_le _ _) (by simp)
      change (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree + weylDeg c ≤ dc + 1
      omega
    · rw [pbwEquiv_yGen_mul, homogeneousComponent_X_mul]
  have hmul_x_pow : ∀ (i : Fin n) (k : ℕ) (c : WeylAlgebra R (Fin n)) (dc : ℕ),
      weylDeg c ≤ dc →
      weylDeg (xGen R i ^ k * c) ≤ k + dc ∧
      homogeneousComponent (k + dc) (pbwEquiv R (xGen R i ^ k * c)) =
        X (Sum.inl i) ^ k * homogeneousComponent dc (pbwEquiv R c) := by
    intro i k
    induction k with
    | zero => intro c dc hdc; simp [hdc]
    | succ k ihk =>
      intro c dc hdc
      obtain ⟨h1, h2⟩ := ihk c dc hdc
      obtain ⟨h3, h4⟩ := hmul_x_gen i _ (k + dc) h1
      rw [pow_succ', mul_assoc]
      have heq : k + 1 + dc = k + dc + 1 := by omega
      refine ⟨by omega, ?_⟩
      rw [heq, h4, h2, ← mul_assoc, ← pow_succ']
  have hmul_y_pow : ∀ (i : Fin n) (k : ℕ) (c : WeylAlgebra R (Fin n)) (dc : ℕ),
      weylDeg c ≤ dc →
      weylDeg (yGen R i ^ k * c) ≤ k + dc ∧
      homogeneousComponent (k + dc) (pbwEquiv R (yGen R i ^ k * c)) =
        X (Sum.inr i) ^ k * homogeneousComponent dc (pbwEquiv R c) := by
    intro i k
    induction k with
    | zero => intro c dc hdc; simp [hdc]
    | succ k ihk =>
      intro c dc hdc
      obtain ⟨h1, h2⟩ := ihk c dc hdc
      obtain ⟨h3, h4⟩ := hmul_y_gen i _ (k + dc) h1
      rw [pow_succ', mul_assoc]
      have heq : k + 1 + dc = k + dc + 1 := by omega
      refine ⟨by omega, ?_⟩
      rw [heq, h4, h2, ← mul_assoc, ← pow_succ']
  have hmul_list_x : ∀ (l : List (Fin n)) (e : Fin n → ℕ) (c : WeylAlgebra R (Fin n)) (dc : ℕ),
      weylDeg c ≤ dc →
      weylDeg (listMonoProd l (xGen R) e * c) ≤ (l.map e).sum + dc ∧
      homogeneousComponent ((l.map e).sum + dc) (pbwEquiv R (listMonoProd l (xGen R) e * c)) =
        listMonoProd l (fun i => X (Sum.inl i)) e * homogeneousComponent dc (pbwEquiv R c) := by
    intro l e
    induction l with
    | nil => intro c dc hdc; simp [listMonoProd_nil, hdc]
    | cons i t iht =>
      intro c dc hdc
      obtain ⟨h1, h2⟩ := iht c dc hdc
      obtain ⟨h3, h4⟩ := hmul_x_pow i (e i) _ ((t.map e).sum + dc) h1
      rw [listMonoProd_cons, listMonoProd_cons, List.map_cons, List.sum_cons, mul_assoc, add_assoc]
      refine ⟨h3, ?_⟩
      rw [h4, h2, ← mul_assoc]
  have hmul_list_y : ∀ (l : List (Fin n)) (e : Fin n → ℕ) (c : WeylAlgebra R (Fin n)) (dc : ℕ),
      weylDeg c ≤ dc →
      weylDeg (listMonoProd l (yGen R) e * c) ≤ (l.map e).sum + dc ∧
      homogeneousComponent ((l.map e).sum + dc) (pbwEquiv R (listMonoProd l (yGen R) e * c)) =
        listMonoProd l (fun i => X (Sum.inr i)) e * homogeneousComponent dc (pbwEquiv R c) := by
    intro l e
    induction l with
    | nil => intro c dc hdc; simp [listMonoProd_nil, hdc]
    | cons i t iht =>
      intro c dc hdc
      obtain ⟨h1, h2⟩ := iht c dc hdc
      obtain ⟨h3, h4⟩ := hmul_y_pow i (e i) _ ((t.map e).sum + dc) h1
      rw [listMonoProd_cons, listMonoProd_cons, List.map_cons, List.sum_cons, mul_assoc, add_assoc]
      refine ⟨h3, ?_⟩
      rw [h4, h2, ← mul_assoc]
  have hmono : ∀ (μ : (Fin n ⊕ Fin n) →₀ ℕ),
      weylDeg (pbwMonomial R μ * b) ≤ μ.sum (fun _ k => k) + d₂ ∧
      homogeneousComponent (μ.sum (fun _ k => k) + d₂) (pbwEquiv R (pbwMonomial R μ * b)) =
        monomial μ 1 * homogeneousComponent d₂ (pbwEquiv R b) := by
    intro μ
    obtain ⟨hx1, hx2⟩ := hmul_list_x (List.finRange n) (fun i => μ (Sum.inl i)) b d₂ hb
    obtain ⟨hy1, hy2⟩ := hmul_list_y (List.finRange n) (fun i => μ (Sum.inr i)) _ _ hx1
    have hsum_eq :
        ((List.finRange n).map (fun i => μ (Sum.inr i))).sum +
          ((List.finRange n).map (fun i => μ (Sum.inl i))).sum = μ.sum (fun _ k => k) := by
      rw [finRange_map_sum, finRange_map_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fintype.sum_sum_type, add_comm]
    unfold pbwMonomial monoProd
    rw [mul_assoc, ← hsum_eq, add_assoc]
    refine ⟨hy1, ?_⟩
    rw [hy2, hx2, ← mul_assoc]
    exact congrArg (· * homogeneousComponent d₂ (pbwEquiv R b)) (monoProd_X_eq_monomial R μ)
  set f := pbwEquiv R a
  have ha_eq : a = ∑ μ ∈ f.support, coeff μ f • pbwMonomial R μ := by
    have h1 := (pbwEquiv R).symm_apply_apply a
    rw [← h1]
    change (pbwEquiv R).symm f = _
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact pbwEquiv_symm_monomial R μ (coeff μ f)
  have hmul_eq : a * b = ∑ μ ∈ f.support, coeff μ f • (pbwMonomial R μ * b) := by
    rw [ha_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => by rw [smul_mul_assoc]
  have hsupp_le : ∀ μ ∈ f.support, μ.sum (fun _ k => k) ≤ d₁ := fun μ hμ =>
    le_trans (Finset.le_sup (f := fun s : (Fin n ⊕ Fin n) →₀ ℕ => s.sum fun _ k => k) hμ) ha
  constructor
  · rw [hmul_eq]
    unfold weylDeg
    rw [map_sum]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun μ hμ => ?_)
    rw [map_smul]
    exact le_trans (totalDegree_smul_le _ _)
      (le_trans (hmono μ).1 (Nat.add_le_add_right (hsupp_le μ hμ) d₂))
  · rw [hmul_eq, map_sum, map_sum]
    have hcomp_f : homogeneousComponent d₁ f =
        ∑ μ ∈ f.support, if μ.sum (fun _ k => k) = d₁ then monomial μ (coeff μ f) else 0 := by
      ext ν
      rw [coeff_homogeneousComponent, coeff_sum]
      change (if ν.sum (fun _ k => k) = d₁ then coeff ν f else 0) = _
      split_ifs with hν
      · symm
        rw [Finset.sum_eq_single ν]
        · rw [if_pos hν, coeff_monomial, if_pos rfl]
        · intro μ _ hμν
          split_ifs
          · rw [coeff_monomial, if_neg hμν]
          · simp
        · intro hnot
          have h0 : coeff ν f = 0 := notMem_support_iff.mp hnot
          rw [h0]
          simp
      · symm
        exact Finset.sum_eq_zero fun μ _ => by
          split_ifs with hμ
          · rw [coeff_monomial, if_neg (fun (h : μ = ν) => hν (h ▸ hμ))]
          · simp
    rw [hcomp_f, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_smul, map_smul]
    have hle := hsupp_le μ hμ
    by_cases heq : μ.sum (fun _ k => k) = d₁
    · rw [if_pos heq, ← heq, (hmono μ).2, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    · rw [if_neg heq, zero_mul]
      have hlt : weylDeg (pbwMonomial R μ * b) < d₁ + d₂ :=
        lt_of_le_of_lt (hmono μ).1 (by omega)
      rw [homogeneousComponent_eq_zero_of_totalDegree_lt hlt, smul_zero]

lemma weylDeg_mul_le {R : Type*} [CommRing R] {n : ℕ} (a b : WeylAlgebra R (Fin n)) :
    weylDeg (a * b) ≤ weylDeg a + weylDeg b :=
  (pbwEquiv_mul_deg_and_top (weylDeg a) (weylDeg b) a b le_rfl le_rfl).1

lemma homogeneousComponent_totalDegree_ne_zero {R : Type*} [CommRing R] {σ : Type*}
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun s => s.sum fun _ k => k)
  intro h0
  have hcoeff := congrArg (coeff μ) h0
  rw [coeff_homogeneousComponent, coeff_zero] at hcoeff
  have hdeg : Finsupp.degree μ = f.totalDegree := hmax.symm
  rw [if_pos hdeg] at hcoeff
  exact mem_support_iff.mp hμ hcoeff

lemma weylDeg_mul {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {a b : WeylAlgebra R (Fin n)} (ha : a ≠ 0) (hb : b ≠ 0) :
    weylDeg (a * b) = weylDeg a + weylDeg b := by
  have ⟨hle, htop⟩ := pbwEquiv_mul_deg_and_top (weylDeg a) (weylDeg b) a b le_rfl le_rfl
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have h0 : homogeneousComponent (weylDeg a + weylDeg b) (pbwEquiv R (a * b)) = 0 :=
    homogeneousComponent_eq_zero_of_totalDegree_lt hlt
  rw [htop] at h0
  have hfa : pbwEquiv R a ≠ 0 := fun h => ha ((pbwEquiv R).injective (by simpa using h))
  have hfb : pbwEquiv R b ≠ 0 := fun h => hb ((pbwEquiv R).injective (by simpa using h))
  exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero hfa)
    (homogeneousComponent_totalDegree_ne_zero hfb) h0

lemma weyl_mul_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {a b : WeylAlgebra R (Fin n)} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have htop := (pbwEquiv_mul_deg_and_top (weylDeg a) (weylDeg b) a b le_rfl le_rfl).2
  rw [hab, map_zero, map_zero] at htop
  have hfa : pbwEquiv R a ≠ 0 := fun h => ha ((pbwEquiv R).injective (by simpa using h))
  have hfb : pbwEquiv R b ≠ 0 := fun h => hb ((pbwEquiv R).injective (by simpa using h))
  exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero hfa)
    (homogeneousComponent_totalDegree_ne_zero hfb) htop.symm

lemma weylDeg_pow {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (a : WeylAlgebra R (Fin n)) {m : ℕ} (hm : 0 < m) :
    weylDeg (a ^ m) = m * weylDeg a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hm), weylDeg_zero, mul_zero]
  · induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have hpow_ne : a ^ (k + 1) ≠ 0 := by
          clear ih hm
          induction (k + 1) with
          | zero =>
            intro h0
            have := congrArg (pbwEquiv R) h0
            rw [pow_zero, pbwEquiv_one, map_zero] at this
            exact one_ne_zero this
          | succ r ihr =>
            rw [pow_succ']
            exact weyl_mul_ne_zero ha ihr
        rw [pow_succ', weylDeg_mul ha hpow_ne, ih (Nat.succ_pos k)]
        ring

lemma weylDeg_weylMap_le {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (a : WeylAlgebra R (Fin n)) :
    weylDeg (weylMap g a) ≤ weylDeg a := by
  unfold weylDeg
  rw [pbwEquiv_weylMap, totalDegree, totalDegree]
  exact Finset.sup_mono (MvPolynomial.support_map_subset g (pbwEquiv R a))

/- ## Section 4: Simplicity and Injectivity in Characteristic Zero -/

lemma weyl_injective_charZero {L : Type*} [Field L] [CharZero L] {n : ℕ}
    (φ : WeylAlgebra L (Fin n) →ₐ[L] WeylAlgebra L (Fin n)) :
    Function.Injective φ := by
  classical
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hex : ∃ a : WeylAlgebra L (Fin n), φ a = 0 ∧ a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    intro a ha
    rw [RingHom.mem_ker] at ha
    rw [Ideal.mem_bot]
    by_contra ha0
    exact ha0 (hall a ha)
  let P : ℕ → Prop := fun d => ∃ a : WeylAlgebra L (Fin n), φ a = 0 ∧ a ≠ 0 ∧ weylDeg a = d
  have hP : ∃ d, P d := by
    obtain ⟨a, hfa, ha0⟩ := hex
    exact ⟨weylDeg a, a, hfa, ha0, rfl⟩
  set d := Nat.find hP
  obtain ⟨a, hfa, ha0, hda⟩ := Nat.find_spec hP
  have hmin : ∀ b : WeylAlgebra L (Fin n), φ b = 0 → b ≠ 0 → d ≤ weylDeg b :=
    fun b hfb hb0 => Nat.find_min' hP ⟨b, hfb, hb0, rfl⟩
  have hderiv_zero : ∀ v : Fin n ⊕ Fin n, pderiv v (pbwEquiv L a) = 0 := by
    intro v
    cases v with
    | inl i =>
      by_contra hp
      let b := a * yGen L i - yGen L i * a
      have hfb : φ b = 0 := by
        simp [b, map_sub, map_mul, hfa]
      have hb_poly : pbwEquiv L b = pderiv (Sum.inl i) (pbwEquiv L a) :=
        pbwEquiv_comm_yGen L i a
      have hb0 : b ≠ 0 := fun h => hp (by rw [← hb_poly, h, map_zero])
      have hdb : weylDeg b < d := by
        change weylDeg b < Nat.find hP
        rw [← hda]
        unfold weylDeg
        rw [hb_poly]
        exact totalDegree_pderiv_lt_of_ne_zero _ _ hp
      exact absurd (hmin b hfb hb0) (not_le_of_gt hdb)
    | inr i =>
      by_contra hp
      let b := xGen L i * a - a * xGen L i
      have hfb : φ b = 0 := by
        simp [b, map_sub, map_mul, hfa]
      have hb_poly : pbwEquiv L b = pderiv (Sum.inr i) (pbwEquiv L a) :=
        pbwEquiv_comm_xGen L i a
      have hb0 : b ≠ 0 := fun h => hp (by rw [← hb_poly, h, map_zero])
      have hdb : weylDeg b < d := by
        change weylDeg b < Nat.find hP
        rw [← hda]
        unfold weylDeg
        rw [hb_poly]
        exact totalDegree_pderiv_lt_of_ne_zero _ _ hp
      exact absurd (hmin b hfb hb0) (not_le_of_gt hdb)
  have hconst : ∀ μ ∈ (pbwEquiv L a).support, μ = 0 := by
    intro μ hμ
    ext v
    by_contra hμv
    have hpos : 0 < μ v := Nat.pos_of_ne_zero hμv
    let μ' := μ - Finsupp.single v 1
    have hμ_eq : μ' + Finsupp.single v 1 = μ := by
      ext u
      by_cases hu : u = v
      · subst hu; simp [μ', Nat.sub_add_cancel hpos]
      · simp [μ', hu]
    have h0 := congrArg (coeff μ') (hderiv_zero v)
    rw [coeff_pderiv, hμ_eq, coeff_zero] at h0
    have hcast : ((μ' v : L) + 1) ≠ 0 := by
      have hne0 : μ' v + 1 ≠ 0 := Nat.succ_ne_zero _
      exact_mod_cast hne0
    have hcoeff_ne : coeff μ (pbwEquiv L a) ≠ 0 := mem_support_iff.mp hμ
    exact mul_ne_zero hcoeff_ne hcast h0
  let c : L := coeff 0 (pbwEquiv L a)
  have ha_eq : pbwEquiv L a = C c := by
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [c]
    · rw [coeff_C, if_neg (Ne.symm hμ)]
      by_contra hne0
      exact hμ (hconst μ (mem_support_iff.mpr hne0))
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, map_zero] at ha_eq
    exact ha0 ((pbwEquiv L).injective (by simpa using ha_eq))
  have ha_alg : a = algebraMap L (WeylAlgebra L (Fin n)) c := by
    apply (pbwEquiv L).injective
    rw [ha_eq, pbwEquiv_algebraMap]
  rw [ha_alg, φ.commutes] at hfa
  have h1 : (1 : WeylAlgebra L (Fin n)) = 0 := by
    calc (1 : WeylAlgebra L (Fin n))
        = algebraMap L _ (c⁻¹ * c) := by rw [inv_mul_cancel₀ hc0, map_one]
      _ = algebraMap L _ c⁻¹ * algebraMap L _ c := map_mul _ _ _
      _ = 0 := by rw [hfa, mul_zero]
  have h10 := congrArg (pbwEquiv L) h1
  rw [pbwEquiv_one, map_zero] at h10
  exact one_ne_zero h10

/- ## Section 5: Characteristic p Center, Free Decomposition, and Representations -/

lemma weyl_mem_center_iff {R : Type*} [CommRing R] {n : ℕ}
    (a : WeylAlgebra R (Fin n)) :
    a ∈ Subalgebra.center R (WeylAlgebra R (Fin n)) ↔
      ∀ v : Fin n ⊕ Fin n, pderiv v (pbwEquiv R a) = 0 := by
  constructor
  · intro ha v
    rw [Subalgebra.mem_center_iff] at ha
    cases v with
    | inl i =>
      rw [← pbwEquiv_comm_yGen, ha (yGen R i), sub_self, map_zero]
    | inr i =>
      rw [← pbwEquiv_comm_xGen, ha (xGen R i), sub_self, map_zero]
  · intro hderiv
    rw [Subalgebra.mem_center_iff]
    have hcomm_x : ∀ i : Fin n, xGen R i * a = a * xGen R i := by
      intro i
      apply sub_eq_zero.mp
      apply (pbwEquiv R).injective
      rw [pbwEquiv_comm_xGen, hderiv (Sum.inr i), map_zero]
    have hcomm_y : ∀ i : Fin n, yGen R i * a = a * yGen R i := by
      intro i
      symm
      apply sub_eq_zero.mp
      apply (pbwEquiv R).injective
      rw [pbwEquiv_comm_yGen, hderiv (Sum.inl i), map_zero]
    let C : Subalgebra R (WeylAlgebra R (Fin n)) :=
      { carrier := { b | b * a = a * b }
        mul_mem' := fun hb hc => by
          change ( _ * _ ) * a = a * ( _ * _ )
          calc _ * _ * a = _ * (_ * a) := mul_assoc _ _ _
            _ = _ * (a * _) := by rw [hc]
            _ = (_ * a) * _ := (mul_assoc _ _ _).symm
            _ = (a * _) * _ := by rw [hb]
            _ = a * (_ * _) := mul_assoc _ _ _
        one_mem' := by simp
        add_mem' := fun hb hc => by
          change (_ + _) * a = a * (_ + _)
          rw [add_mul, mul_add, hb, hc]
        zero_mem' := by simp
        algebraMap_mem' := fun r => Algebra.commutes r a }
    let gC : WeylAlgebra R (Fin n) →ₐ[R] C :=
      weylLift (fun v => ⟨WeylAlgebra.of R v, by
        cases v with
        | inl i => exact hcomm_x i
        | inr i => exact hcomm_y i⟩)
      (fun i j => Subtype.ext (WeylAlgebra.of_inl_mul_comm R i j))
      (fun i j => Subtype.ext (WeylAlgebra.of_inr_mul_comm R i j))
      (fun hij => Subtype.ext (WeylAlgebra.of_inl_mul_of_inr_of_ne R hij))
      (fun i => Subtype.ext (WeylAlgebra.of_inl_mul_of_inr_self R i))
    have hid : C.val.comp gC = AlgHom.id R _ := by
      apply weyl_algHom_ext
      intro v
      simp [gC]
    intro b
    have hb_eq : (gC b : WeylAlgebra R (Fin n)) = b := congrArg (fun f => f b) hid
    exact hb_eq ▸ (gC b).2

lemma pbwMonomial_single (R : Type*) [CommRing R] {n : ℕ} (v : Fin n ⊕ Fin n) (m : ℕ) :
    pbwMonomial R (Finsupp.single v m) = WeylAlgebra.of R v ^ m := by
  unfold pbwMonomial
  cases v with
  | inl i =>
    have hy : monoProd (yGen R) (fun j => (Finsupp.single (Sum.inl i) m : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr j)) = 1 := by
      rw [monoProd_congr (e₂ := fun _ => 0) (fun j => by simp), monoProd_zero]
    have hx : monoProd (xGen R) (fun j => (Finsupp.single (Sum.inl i) m : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl j)) = xGen R i ^ m := by
      rw [monoProd_congr (e₂ := fun j => if j = i then m else 0) (fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]), monoProd_single]
    rw [hy, hx, one_mul]
  | inr i =>
    have hx : monoProd (xGen R) (fun j => (Finsupp.single (Sum.inr i) m : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl j)) = 1 := by
      rw [monoProd_congr (e₂ := fun _ => 0) (fun j => by simp), monoProd_zero]
    have hy : monoProd (yGen R) (fun j => (Finsupp.single (Sum.inr i) m : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr j)) = yGen R i ^ m := by
      rw [monoProd_congr (e₂ := fun j => if j = i then m else 0) (fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]), monoProd_single]
    rw [hx, hy, mul_one]

lemma of_pow_p_mem_center (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ}
    (v : Fin n ⊕ Fin n) :
    WeylAlgebra.of k v ^ p ∈ Subalgebra.center k (WeylAlgebra k (Fin n)) := by
  rw [weyl_mem_center_iff, ← pbwMonomial_single, pbwEquiv_pbwMonomial]
  intro w
  rw [pderiv_monomial]
  by_cases hw : w = v
  · subst hw; simp
  · rw [Finsupp.single_eq_of_ne hw, Nat.cast_zero, mul_zero, map_zero]

/-- Algebra embedding of `MvPolynomial (Fin n ⊕ Fin n) k` into the center of `WeylAlgebra k (Fin n)`
in characteristic `p`, sending `X v ↦ (of k v) ^ p`. -/
noncomputable def centerEmb (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n) k →ₐ[k] Subalgebra.center k (WeylAlgebra k (Fin n)) :=
  MvPolynomial.aeval (fun v =>
    (⟨WeylAlgebra.of k v ^ p, of_pow_p_mem_center k p v⟩ :
      Subalgebra.center k (WeylAlgebra k (Fin n))))

noncomputable def centerVal (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n) k →ₐ[k] WeylAlgebra k (Fin n) :=
  (Subalgebra.center k (WeylAlgebra k (Fin n))).val.comp (centerEmb k p)

lemma centerVal_mem_center (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    centerVal k p f ∈ Subalgebra.center k (WeylAlgebra k (Fin n)) :=
  (centerEmb k p f).2

@[simp]
lemma centerVal_X (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ}
    (v : Fin n ⊕ Fin n) :
    centerVal k p (X v) = WeylAlgebra.of k v ^ p := by
  simp [centerVal, centerEmb]

lemma centerVal_monomial_one (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ}
    (ν : (Fin n ⊕ Fin n) →₀ ℕ) :
    centerVal k p (monomial ν 1) = pbwMonomial k (p • ν) := by
  rw [← monoProd_X_eq_monomial k ν, map_mul]
  unfold pbwMonomial
  congr 1
  · change (centerVal k p).toMonoidHom (monoProd _ _) =
      monoProd (yGen k) (fun i => p * ν (Sum.inr i))
    rw [monoProd_map, monoProd_mul_exp]
    congr 1; funext i; exact centerVal_X k p (Sum.inr i)
  · change (centerVal k p).toMonoidHom (monoProd _ _) =
      monoProd (xGen k) (fun i => p * ν (Sum.inl i))
    rw [monoProd_map, monoProd_mul_exp]
    congr 1; funext i; exact centerVal_X k p (Sum.inl i)

lemma centerVal_monomial (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ}
    (ν : (Fin n ⊕ Fin n) →₀ ℕ) (c : k) :
    centerVal k p (monomial ν c) = c • pbwMonomial k (p • ν) := by
  have h1 : monomial ν c = c • monomial ν (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, centerVal_monomial_one]

lemma pbwEquiv_centerVal_coeff (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) k) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    coeff μ (pbwEquiv k (centerVal k p f)) =
      if ∀ v, p ∣ μ v then coeff (μ.mapRange (· / p) (Nat.zero_div p)) f else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction f using MvPolynomial.induction_on' with
  | monomial ν c =>
    rw [centerVal_monomial, map_smul, pbwEquiv_pbwMonomial, smul_monomial, smul_eq_mul, mul_one,
      coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1
      have hmap : (p • ν).mapRange (· / p) (Nat.zero_div p) = ν := by
        ext v; simp [Nat.mul_div_cancel_left _ hp]
      rw [hmap, coeff_monomial, if_pos rfl]
    · exfalso
      apply h2
      intro v
      rw [← h1]
      exact dvd_mul_right p (ν v)
    · rw [coeff_monomial, if_neg]
      intro hEq
      apply h1
      ext v
      have hv := congrArg (fun m => m v) hEq
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at hv ⊢
      rw [hv]
      exact Nat.mul_div_cancel' (h2 v)
    · rfl
  | add g₁ g₂ h₁ h₂ =>
    rw [map_add, map_add, coeff_add, h₁, h₂]
    split_ifs <;> simp

lemma centerVal_injective (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} :
    Function.Injective (centerVal k p (n := n)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  intro f g hfg
  ext ν
  have h1 := congrArg (fun a => coeff (p • ν) (pbwEquiv k a)) hfg
  rw [pbwEquiv_centerVal_coeff, pbwEquiv_centerVal_coeff] at h1
  have hdvd : ∀ v, p ∣ (p • ν) v := fun v => dvd_mul_right p (ν v)
  rw [if_pos hdvd, if_pos hdvd] at h1
  have hmap : (p • ν).mapRange (· / p) (Nat.zero_div p) = ν := by
    ext v; simp [Nat.mul_div_cancel_left _ hp]
  rw [hmap] at h1
  exact h1

lemma centerEmb_surjective (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} :
    Function.Surjective (centerEmb k p (n := n)) := by
  intro ⟨z, hz⟩
  have hderiv := (weyl_mem_center_iff z).mp hz
  have hdvd : ∀ μ ∈ (pbwEquiv k z).support, ∀ v, p ∣ μ v := by
    intro μ hμ v
    by_cases h0 : μ v = 0
    · rw [h0]; exact dvd_zero p
    · have hpos : 0 < μ v := Nat.pos_of_ne_zero h0
      let μ' := μ - Finsupp.single v 1
      have hμ_eq : μ' + Finsupp.single v 1 = μ := by
        ext u
        by_cases hu : u = v
        · subst hu; simp [μ', Nat.sub_add_cancel hpos]
        · simp [μ', hu]
      have hpd := congrArg (coeff μ') (hderiv v)
      rw [coeff_pderiv, hμ_eq, coeff_zero] at hpd
      have hsub : ((μ' v : k) + 1) = ((μ v : ℕ) : k) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        congr 1
        simp [μ', Nat.sub_add_cancel hpos]
      rw [hsub] at hpd
      have hcast0 : ((μ v : ℕ) : k) = 0 :=
        (mul_eq_zero.mp hpd).resolve_left (mem_support_iff.mp hμ)
      exact (CharP.cast_eq_zero_iff k p (μ v)).mp hcast0
  let f : MvPolynomial (Fin n ⊕ Fin n) k :=
    ∑ μ ∈ (pbwEquiv k z).support, monomial (μ.mapRange (· / p) (Nat.zero_div p)) (coeff μ (pbwEquiv k z))
  refine ⟨f, Subtype.ext ?_⟩
  change centerVal k p f = z
  apply (pbwEquiv k).injective
  ext μ
  rw [pbwEquiv_centerVal_coeff]
  split_ifs with hμ_dvd
  · simp only [f, coeff_sum]
    by_cases hmem : μ ∈ (pbwEquiv k z).support
    · rw [Finset.sum_eq_single μ]
      · rw [coeff_monomial, if_pos rfl]
      · intro τ hτ hτμ
        rw [coeff_monomial, if_neg]
        intro hEq
        apply hτμ
        ext v
        have hv := congrArg (fun m => m v) hEq
        simp only [Finsupp.mapRange_apply] at hv
        rw [← Nat.mul_div_cancel' (hdvd τ hτ v), ← Nat.mul_div_cancel' (hμ_dvd v), hv]
      · intro hnot; exact absurd hmem hnot
    · rw [notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun τ hτ => by
        rw [coeff_monomial, if_neg]
        intro hEq
        apply hmem
        have hτμ : τ = μ := by
          ext v
          have hv := congrArg (fun m => m v) hEq
          simp only [Finsupp.mapRange_apply] at hv
          rw [← Nat.mul_div_cancel' (hdvd τ hτ v), ← Nat.mul_div_cancel' (hμ_dvd v), hv]
        exact hτμ ▸ hτ
  · symm
    by_contra hne
    exact hμ_dvd (hdvd μ (mem_support_iff.mpr hne))

/-- Algebra equivalence between `MvPolynomial (Fin n ⊕ Fin n) k` and the center of
`WeylAlgebra k (Fin n)` in prime characteristic `p`. -/
noncomputable def centerEquiv (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n) k ≃ₐ[k] Subalgebra.center k (WeylAlgebra k (Fin n)) :=
  AlgEquiv.ofBijective (centerEmb k p)
    ⟨fun _ _ h => centerVal_injective k p (congrArg Subtype.val h), centerEmb_surjective k p⟩

lemma weylMap_centerVal {k E : Type*} [CommRing k] [CommRing E] (p : ℕ) [CharP k p] [CharP E p]
    {n : ℕ} (g : k →+* E) (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    weylMap g (centerVal k p f) = centerVal E p (MvPolynomial.map g f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial ν c =>
    rw [centerVal_monomial, weylMap_smul, weylMap_pbwMonomial, map_monomial, centerVal_monomial]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

lemma weylDeg_centerVal (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    weylDeg (centerVal k p f) = p * f.totalDegree := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold weylDeg
  rw [totalDegree, totalDegree]
  have hsupp : (pbwEquiv k (centerVal k p f)).support = f.support.image (p • ·) := by
    ext μ
    simp only [mem_support_iff, Finset.mem_image, pbwEquiv_centerVal_coeff]
    constructor
    · intro h
      split_ifs at h with hdvd
      · refine ⟨μ.mapRange (· / p) (Nat.zero_div p), h, ?_⟩
        ext v; simp [Nat.mul_div_cancel' (hdvd v)]
      · exact absurd rfl h
    · rintro ⟨ν, hν, rfl⟩
      have hdvd : ∀ v, p ∣ (p • ν) v := fun v => dvd_mul_right p (ν v)
      rw [if_pos hdvd]
      have hmap : (p • ν).mapRange (· / p) (Nat.zero_div p) = ν := by
        ext v; simp [Nat.mul_div_cancel_left _ hp]
      rw [hmap]
      exact hν
  rw [hsupp, Finset.sup_image]
  have hsum : ∀ ν : (Fin n ⊕ Fin n) →₀ ℕ,
      (p • ν).sum (fun _ m => m) = p * ν.sum (fun _ m => m) := by
    intro ν
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by simp
  have heq : (f.support.sup fun x => (p • x).sum fun _ m => m) =
      f.support.sup fun x => p * (x.sum fun _ m => m) :=
    Finset.sup_congr rfl fun ν _ => hsum ν
  rw [show (fun x : (Fin n ⊕ Fin n) →₀ ℕ => (p • x).sum fun _ m => m) =
      ((fun s : (Fin n ⊕ Fin n) →₀ ℕ => s.sum fun _ m => m) ∘ (p • ·)) from rfl] at heq
  rw [heq]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ν hν => ?_
    exact Nat.mul_le_mul_left p (Finset.le_sup (f := fun s : (Fin n ⊕ Fin n) →₀ ℕ => s.sum fun _ m => m) hν)
  · by_cases hempty : f.support = ∅
    · simp [hempty]
    · have hne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨ν, hν, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun s => s.sum fun _ m => m)
      rw [hmax]
      exact Finset.le_sup (f := fun x : (Fin n ⊕ Fin n) →₀ ℕ => p * (x.sum fun _ m => m)) hν

/- ### Free Basis over the Center in Characteristic p -/

abbrev RemIdx (n p : ℕ) := (Fin n ⊕ Fin n) → Fin p

noncomputable def remToFinsupp {n p : ℕ} (r : RemIdx n p) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => (r v).val)

noncomputable def finsuppDiv {n : ℕ} (p : ℕ) (μ : (Fin n ⊕ Fin n) →₀ ℕ) : (Fin n ⊕ Fin n) →₀ ℕ :=
  μ.mapRange (· / p) (Nat.zero_div p)

def finsuppMod {n p : ℕ} [Fact p.Prime] (μ : (Fin n ⊕ Fin n) →₀ ℕ) : RemIdx n p :=
  fun v => ⟨μ v % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

lemma remToFinsupp_apply {n p : ℕ} (r : RemIdx n p) (v : Fin n ⊕ Fin n) :
    remToFinsupp r v = (r v).val := rfl

lemma finsupp_div_add_mod {n p : ℕ} [Fact p.Prime] (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    p • finsuppDiv p μ + remToFinsupp (finsuppMod (p := p) μ) = μ := by
  ext v
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsuppDiv,
    Finsupp.mapRange_apply, remToFinsupp_apply, finsuppMod]
  exact Nat.div_add_mod (μ v) p

lemma finsupp_div_mod_unique {n p : ℕ} [Fact p.Prime]
    {ν₁ ν₂ : (Fin n ⊕ Fin n) →₀ ℕ} {r₁ r₂ : RemIdx n p}
    (h : p • ν₁ + remToFinsupp r₁ = p • ν₂ + remToFinsupp r₂) :
    ν₁ = ν₂ ∧ r₁ = r₂ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hfun : ∀ v, p * ν₁ v + (r₁ v).val = p * ν₂ v + (r₂ v).val := fun v => by
    have hv := congrArg (fun m => m v) h
    simpa [remToFinsupp_apply] using hv
  constructor
  · ext v
    have h1 := congrArg (· / p) (hfun v)
    rw [Nat.mul_add_div hp, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (r₁ v).isLt, Nat.div_eq_of_lt (r₂ v).isLt, add_zero, add_zero] at h1
    exact h1
  · funext v
    apply Fin.ext
    have h2 := congrArg (· % p) (hfun v)
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (r₁ v).isLt, Nat.mod_eq_of_lt (r₂ v).isLt] at h2
    exact h2

noncomputable def remBasisElem (k : Type*) [CommRing k] (p : ℕ) {n : ℕ}
    (r : RemIdx n p) : WeylAlgebra k (Fin n) :=
  pbwMonomial k (remToFinsupp r)

lemma centerVal_mul_remBasisElem (k : Type*) [CommRing k] (p : ℕ) [CharP k p] {n : ℕ}
    (ν : (Fin n ⊕ Fin n) →₀ ℕ) (r : RemIdx n p) :
    centerVal k p (monomial ν 1) * remBasisElem k p r =
      pbwMonomial k (p • ν + remToFinsupp r) := by
  rw [centerVal_monomial_one, remBasisElem]
  unfold pbwMonomial
  have hcomm_x : Commute (monoProd (xGen k) (fun i => (p • ν) (Sum.inl i)))
      (monoProd (yGen k) (fun i => remToFinsupp r (Sum.inr i))) := by
    rw [show (fun i => (p • ν) (Sum.inl i)) = (fun i => p * ν (Sum.inl i)) from rfl,
      monoProd_mul_exp]
    symm
    apply monoProd_commute_left
    intro j
    symm
    apply monoProd_commute_left
    intro i
    exact (Subalgebra.mem_center_iff.mp (of_pow_p_mem_center k p (Sum.inl j)) (yGen k i)).symm
  calc monoProd (yGen k) (fun i => (p • ν) (Sum.inr i)) *
        monoProd (xGen k) (fun i => (p • ν) (Sum.inl i)) *
        (monoProd (yGen k) (fun i => remToFinsupp r (Sum.inr i)) *
         monoProd (xGen k) (fun i => remToFinsupp r (Sum.inl i)))
      = monoProd (yGen k) (fun i => (p • ν) (Sum.inr i)) *
        (monoProd (xGen k) (fun i => (p • ν) (Sum.inl i)) *
         monoProd (yGen k) (fun i => remToFinsupp r (Sum.inr i))) *
        monoProd (xGen k) (fun i => remToFinsupp r (Sum.inl i)) := by simp [mul_assoc]
    _ = monoProd (yGen k) (fun i => (p • ν) (Sum.inr i)) *
        (monoProd (yGen k) (fun i => remToFinsupp r (Sum.inr i)) *
         monoProd (xGen k) (fun i => (p • ν) (Sum.inl i))) *
        monoProd (xGen k) (fun i => remToFinsupp r (Sum.inl i)) := by rw [hcomm_x.eq]
    _ = (monoProd (yGen k) (fun i => (p • ν) (Sum.inr i)) *
         monoProd (yGen k) (fun i => remToFinsupp r (Sum.inr i))) *
        (monoProd (xGen k) (fun i => (p • ν) (Sum.inl i)) *
         monoProd (xGen k) (fun i => remToFinsupp r (Sum.inl i))) := by simp [mul_assoc]
    _ = monoProd (yGen k) (fun i => (p • ν + remToFinsupp r) (Sum.inr i)) *
        monoProd (xGen k) (fun i => (p • ν + remToFinsupp r) (Sum.inl i)) := by
        rw [← monoProd_add (yGen k) _ _ (fun i j => WeylAlgebra.of_inr_mul_comm k i j),
          ← monoProd_add (xGen k) _ _ (fun i j => WeylAlgebra.of_inl_mul_comm k i j)]
        rfl

lemma pbwEquiv_centerVal_mul_remBasisElem (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} (c : RemIdx n p → MvPolynomial (Fin n ⊕ Fin n) k)
    (ν : (Fin n ⊕ Fin n) →₀ ℕ) (r : RemIdx n p) :
    coeff (p • ν + remToFinsupp r)
      (pbwEquiv k (∑ s : RemIdx n p, centerVal k p (c s) * remBasisElem k p s)) =
      coeff ν (c r) := by
  rw [map_sum, coeff_sum]
  have hterm : ∀ s : RemIdx n p, ∀ f : MvPolynomial (Fin n ⊕ Fin n) k,
      coeff (p • ν + remToFinsupp r) (pbwEquiv k (centerVal k p f * remBasisElem k p s)) =
        if s = r then coeff ν f else 0 := by
    intro s f
    induction f using MvPolynomial.induction_on' with
    | monomial τ a =>
      have h1 : monomial τ a = a • monomial τ (1 : k) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_mul_assoc, centerVal_mul_remBasisElem, map_smul,
        pbwEquiv_pbwMonomial, smul_monomial, smul_eq_mul, mul_one, coeff_monomial,
        smul_monomial, smul_eq_mul, mul_one, coeff_monomial]
      split_ifs with heq hsr hτν hsr hτν
      · rfl
      · exfalso; exact hτν (finsupp_div_mod_unique heq).1
      · exfalso; exact hsr (finsupp_div_mod_unique heq).2
      · exfalso; exact heq (by subst hsr; subst hτν; rfl)
      · rfl
      · rfl
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, add_mul, map_add, coeff_add, h₁, h₂, coeff_add]
      split_ifs <;> simp
  simp_rw [hterm]
  simp

noncomputable def remCoord (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] {n : ℕ}
    (r : RemIdx n p) (a : WeylAlgebra k (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) k :=
  ∑ μ ∈ (pbwEquiv k a).support,
    if finsuppMod (p := p) μ = r then monomial (finsuppDiv p μ) (coeff μ (pbwEquiv k a)) else 0

lemma remCoord_expand (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
    (a : WeylAlgebra k (Fin n)) :
    a = ∑ r : RemIdx n p, centerVal k p (remCoord k p r a) * remBasisElem k p r := by
  set f := pbwEquiv k a
  have ha_eq : a = ∑ μ ∈ f.support, coeff μ f • pbwMonomial k μ := by
    have h1 := (pbwEquiv k).symm_apply_apply a
    rw [← h1]
    change (pbwEquiv k).symm f = _
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => pbwEquiv_symm_monomial k μ (coeff μ f)
  conv_lhs => rw [ha_eq]
  simp_rw [remCoord, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_eq_single (finsuppMod (p := p) μ)]
  · rw [if_pos rfl]
    have h1 : monomial (finsuppDiv p μ) (coeff μ f) =
        coeff μ f • monomial (finsuppDiv p μ) (1 : k) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul, smul_mul_assoc, centerVal_mul_remBasisElem, finsupp_div_add_mod]
  · intro r _ hr
    rw [if_neg (Ne.symm hr), map_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma remCoord_unique (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
    (c : RemIdx n p → MvPolynomial (Fin n ⊕ Fin n) k) (r : RemIdx n p) :
    remCoord k p r (∑ s : RemIdx n p, centerVal k p (c s) * remBasisElem k p s) = c r := by
  ext ν
  have h1 := pbwEquiv_centerVal_mul_remBasisElem k p c ν r
  have h2 := pbwEquiv_centerVal_mul_remBasisElem k p
    (fun s => remCoord k p s (∑ t : RemIdx n p, centerVal k p (c t) * remBasisElem k p t)) ν r
  rw [← remCoord_expand k p] at h2
  rw [← h2, h1]

lemma remCoord_weylMap {k E : Type*} [CommRing k] [CommRing E] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP E p] {n : ℕ}
    (g : k →+* E) (r : RemIdx n p) (a : WeylAlgebra k (Fin n)) :
    remCoord E p r (weylMap g a) = MvPolynomial.map g (remCoord k p r a) := by
  have hexp : weylMap g a =
      ∑ s : RemIdx n p, centerVal E p (MvPolynomial.map g (remCoord k p s a)) * remBasisElem E p s := by
    conv_lhs => rw [remCoord_expand k p a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, weylMap_centerVal, remBasisElem, weylMap_pbwMonomial]
    rfl
  rw [hexp, remCoord_unique]

/- ### Common Eigenvectors and Universal Representation Surjectivity -/

lemma list_prod_ne_zero {E : Type*} [Field E] {l : List E} (h : ∀ x ∈ l, x ≠ 0) :
    l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

lemma charP_moduleEnd {E V : Type*} [Field E] (p : ℕ) [CharP E p]
    [AddCommGroup V] [Module E V] [Nontrivial V] :
    CharP (Module.End E V) p := by
  have hinj : Function.Injective (algebraMap E (Module.End E V)) := by
    intro a b hab
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := congrArg (fun f : Module.End E V => f v) hab
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at h1
    exact smul_left_injective E hv h1
  exact (RingHom.charP_iff_charP (algebraMap E (Module.End E V)) p).mp inferInstance

lemma commute_add_pow_prime {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {a b : A} (h : Commute a b) :
    (a + b) ^ p = a ^ p + b ^ p := by
  have hp : p.Prime := Fact.out
  rw [h.add_pow, Finset.sum_range_succ]
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
  conv_lhs => rw [hp1]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul,
    Nat.sub_zero, Nat.sub_self, ← hp1]
  have hmid : ∑ k ∈ Finset.range (p - 1), a ^ (k + 1) * b ^ (p - (k + 1)) * ↑(p.choose (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
    have h0 : ((p.choose (k + 1) : ℕ) : A) = 0 := (CharP.cast_eq_zero_iff A p _).mpr hdvd
    rw [h0, mul_zero]
  rw [hmid, zero_add, add_comm]

lemma commute_sub_pow_prime {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {a b : A} (h : Commute a b) :
    (a - b) ^ p = a ^ p - b ^ p := by
  have hcomm : Commute (a - b) b := h.sub_left (Commute.refl b)
  have h1 := commute_add_pow_prime p hcomm
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

lemma isAlgClosed_exists_pth_root {E : Type*} [Field E] [IsAlgClosed E]
    (p : ℕ) [Fact p.Prime] (c : E) :
    ∃ r : E, r ^ p = c := by
  have hp : p.Prime := Fact.out
  let f : Polynomial E := Polynomial.X ^ p - Polynomial.C c
  have hdeg : f.degree ≠ 0 := by
    have hnat : f.natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        exact hp.pos
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnat; exact hp.ne_zero hnat.symm),
      hnat]
    exact_mod_cast hp.ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg
  refine ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact hr

lemma exists_common_eigenvector {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Nontrivial V] :
    ∀ {m : ℕ} (T : Fin m → Module.End E V),
      (∀ i j, Commute (T i) (T j)) →
      ∃ (w : V) (lam : Fin m → E), w ≠ 0 ∧ ∀ i, T i w = lam i • w := by
  intro m
  induction m generalizing V with
  | zero =>
    intro T _
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    exact ⟨w, Fin.elim0, hw, fun i => i.elim0⟩
  | succ m ih =>
    intro T hcomm
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T 0)
    let W : Submodule E V := (T 0).eigenspace c
    have hW_nontriv : Nontrivial W := by
      obtain ⟨v, hv_mem, hv0⟩ := hc.exists_hasEigenvector
      exact ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have hinv : ∀ i : Fin m, ∀ w ∈ W, T i.succ w ∈ W := by
      intro i w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have hc0 : T 0 (T i.succ w) = T i.succ (T 0 w) := by
        change (T 0 * T i.succ) w = (T i.succ * T 0) w
        rw [(hcomm 0 i.succ).eq]
      rw [hc0, hw, map_smul]
    let T' : Fin m → Module.End E W := fun i =>
      (T i.succ).restrict (fun w hw => hinv i w hw)
    have hcomm' : ∀ i j, Commute (T' i) (T' j) := by
      intro i j
      apply LinearMap.ext
      intro ⟨w, hw⟩
      apply Subtype.ext
      change (T i.succ * T j.succ) w = (T j.succ * T i.succ) w
      rw [(hcomm i.succ j.succ).eq]
    obtain ⟨⟨w, hwW⟩, lam', hw0, hlam'⟩ := ih T' hcomm'
    refine ⟨w, Fin.cons c lam', fun h => hw0 (Subtype.ext h), fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa using Module.End.mem_eigenspace_iff.mp hwW
    · intro j
      simpa [T'] using congrArg Subtype.val (hlam' j)

/-- Commutator of `b j` with `monoProd a e` in any ring satisfying Weyl relations. -/
lemma ring_b_mul_monoProd_a {A : Type*} [Ring A] {n : ℕ}
    (a b : Fin n → A)
    (haa : ∀ i j, Commute (a i) (a j))
    (hab_ne : ∀ {i j}, i ≠ j → Commute (a i) (b j))
    (hab_self : ∀ i, a i * b i = b i * a i + 1)
    (j : Fin n) (e : Fin n → ℕ) :
    b j * monoProd a e =
      monoProd a e * b j - (e j : A) * monoProd a (Function.update e j (e j - 1)) := by
  have hsplit := monoProd_split a e j haa
  have hrest_comm : Commute (monoProd a (Function.update e j 0)) (b j) := by
    symm
    unfold monoProd
    induction List.finRange n with
    | nil => exact Commute.one_right _
    | cons k t ih =>
      rw [listMonoProd_cons]
      refine Commute.mul_right ?_ ih
      by_cases hkj : k = j
      · subst hkj; simp [Commute.one_right]
      · exact (hab_ne hkj).symm.pow_right _
  have hsplit2 : monoProd a (Function.update e j (e j - 1)) =
      a j ^ (e j - 1) * monoProd a (Function.update e j 0) := by
    have := monoProd_split a (Function.update e j (e j - 1)) j haa
    simpa [Function.update_idem] using this
  have hcomm_pow := comm_pow_left (hab_self j) (e j)
  have hsub : b j * a j ^ e j = a j ^ e j * b j - (e j : A) * a j ^ (e j - 1) :=
    eq_sub_of_add_eq hcomm_pow.symm
  rw [hsplit, ← mul_assoc, hsub, sub_mul, mul_assoc, hrest_comm.eq.symm, ← mul_assoc,
    hsplit2, mul_assoc, mul_assoc]

abbrev Idx (n p : ℕ) := Fin n → Fin p

lemma weyl_action_b_pow_on_monoProd {E V : Type*} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}
    (a b : Fin n → Module.End E V)
    (haa : ∀ i j, Commute (a i) (a j))
    (hab_ne : ∀ {i j}, i ≠ j → Commute (a i) (b j))
    (hab_self : ∀ i, a i * b i = b i * a i + 1)
    (w₀ : V) (hb0 : ∀ i, b i w₀ = 0)
    (j : Fin n) (e : Fin n → ℕ) :
    ∀ k : ℕ,
      (b j ^ k) (monoProd a e w₀) =
        if k ≤ e j then
          ((-1 : E) ^ k * ((e j).descFactorial k : E)) •
            monoProd a (Function.update e j (e j - k)) w₀
        else 0 := by
  intro k
  induction k generalizing e with
  | zero =>
    simp [Function.update_eq_self]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih e]
    split_ifs with h1 h2 h2
    · have hstep : b j (monoProd a (Function.update e j (e j - k)) w₀) =
          -(((e j - k : ℕ) : E)) •
            monoProd a (Function.update e j (e j - (k + 1))) w₀ := by
        change (b j * monoProd a (Function.update e j (e j - k))) w₀ = _
        rw [ring_b_mul_monoProd_a a b haa hab_ne hab_self j (Function.update e j (e j - k))]
        simp only [LinearMap.sub_apply, Module.End.mul_apply, hb0 j, map_zero, zero_sub,
          Function.update_self, Function.update_idem, Nat.sub_sub]
        change -(↑(e j - k) * monoProd a (Function.update e j (e j - (k + 1)))) w₀ = _
        have hnat : ((e j - k : ℕ) : Module.End E V) = algebraMap E (Module.End E V) ((e j - k : ℕ) : E) :=
          (map_natCast (algebraMap E (Module.End E V)) (e j - k)).symm
        rw [hnat, ← Algebra.smul_def, LinearMap.smul_apply, ← neg_smul]
      rw [map_smul, hstep, smul_smul, Nat.descFactorial_succ]
      congr 1
      push_cast
      rw [pow_succ']
      ring
    · -- `k ≤ e j` and `¬ (k + 1 ≤ e j)`, so `e j = k`!
      have hek : e j = k := by omega
      rw [map_smul]
      have h0 : b j (monoProd a (Function.update e j (e j - k)) w₀) = 0 := by
        change (b j * monoProd a (Function.update e j (e j - k))) w₀ = 0
        rw [ring_b_mul_monoProd_a a b haa hab_ne hab_self j (Function.update e j (e j - k))]
        simp [hek, hb0 j]
      rw [h0, smul_zero]
    · omega
    · simp

lemma weyl_action_monoProd_b_on_monoProd_a {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {n : ℕ} (a b : Fin n → Module.End E V)
    (haa : ∀ i j, Commute (a i) (a j))
    (hab_ne : ∀ {i j}, i ≠ j → Commute (a i) (b j))
    (hab_self : ∀ i, a i * b i = b i * a i + 1)
    (w₀ : V) (hb0 : ∀ i, b i w₀ = 0)
    (l : List (Fin n)) (hl : l.Nodup) (e₁ e₂ : Fin n → ℕ) :
    listMonoProd l b e₁ (monoProd a e₂ w₀) =
      if ∀ i ∈ l, e₁ i ≤ e₂ i then
        ((l.map (fun i => (-1 : E) ^ e₁ i * ((e₂ i).descFactorial (e₁ i) : E))).prod) •
          monoProd a (fun j => if j ∈ l then e₂ j - e₁ j else e₂ j) w₀
      else 0 := by
  induction l generalizing e₂ with
  | nil =>
    simp [listMonoProd_nil]
  | cons i t ih =>
    rw [List.nodup_cons] at hl
    rw [listMonoProd_cons, Module.End.mul_apply, ih hl.2 e₂]
    by_cases ht : ∀ j ∈ t, e₁ j ≤ e₂ j
    · rw [if_pos ht, map_smul, weyl_action_b_pow_on_monoProd a b haa hab_ne hab_self w₀ hb0 i]
      have hi_not : i ∉ t := hl.1
      simp only [hi_not, ite_false]
      by_cases hi : e₁ i ≤ e₂ i
      · have hall : ∀ j ∈ i :: t, e₁ j ≤ e₂ j := fun j hj =>
          (List.mem_cons.mp hj).elim (fun h => h ▸ hi) (ht j)
        rw [if_pos hi, if_pos hall, smul_smul, List.map_cons, List.prod_cons, mul_comm]
        congr 1
        · congr 1
          apply monoProd_congr
          intro j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
      · have hnot : ¬ ∀ j ∈ i :: t, e₁ j ≤ e₂ j := fun h => hi (h i List.mem_cons_self)
        rw [if_neg hi, if_neg hnot, smul_zero]
    · have hnot : ¬ ∀ j ∈ i :: t, e₁ j ≤ e₂ j := fun h => ht (fun j hj => h j (List.mem_cons_of_mem i hj))
      rw [if_neg ht, if_neg hnot, map_zero]

lemma weyl_rep_linearIndependent {E V : Type*} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p]
    [AddCommGroup V] [Module E V] {n : ℕ}
    (a b : Fin n → Module.End E V)
    (haa : ∀ i j, Commute (a i) (a j))
    (hab_ne : ∀ {i j}, i ≠ j → Commute (a i) (b j))
    (hab_self : ∀ i, a i * b i = b i * a i + 1)
    (w₀ : V) (hw₀ : w₀ ≠ 0) (hb0 : ∀ i, b i w₀ = 0) :
    LinearIndependent E (fun s : Idx n p => monoProd a (fun i => (s i).val) w₀) := by
  classical
  have hp : p.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (Idx n p) := Finset.univ.filter (fun s => c s ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  obtain ⟨s₀, hs₀S, hmax⟩ := Finset.exists_max_image S (fun s => ∑ i : Fin n, (s i).val) hSne
  have hs₀ : c s₀ ≠ 0 := (Finset.mem_filter.mp hs₀S).2
  have happly := congrArg (fun x => monoProd b (fun i => (s₀ i).val) x) hc
  rw [map_zero, map_sum] at happly
  have hzero_other : ∀ s : Idx n p, s ≠ s₀ →
      monoProd b (fun i => (s₀ i).val) (c s • monoProd a (fun i => (s i).val) w₀) = 0 := by
    intro s hss₀
    by_cases hcs : c s = 0
    · simp [hcs]
    · rw [map_smul]
      have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcs⟩
      have hsum_le : ∑ i : Fin n, (s i).val ≤ ∑ i : Fin n, (s₀ i).val := hmax s hsS
      have hex_lt : ∃ i : Fin n, (s i).val < (s₀ i).val := by
        by_contra hall
        push Not at hall
        have heq_sum : ∀ i ∈ (Finset.univ : Finset (Fin n)), (s₀ i).val = (s i).val := by
          have := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
            (f := fun i => (s₀ i).val) (g := fun i => (s i).val) (fun i _ => hall i)
          exact this.mp (le_antisymm (Finset.sum_le_sum fun i _ => hall i) hsum_le)
        apply hss₀
        funext i
        exact Fin.ext (heq_sum i (Finset.mem_univ i)).symm
      obtain ⟨j, hj⟩ := hex_lt
      change c s • listMonoProd (List.finRange n) b (fun i => (s₀ i).val)
        (monoProd a (fun i => (s i).val) w₀) = 0
      rw [weyl_action_monoProd_b_on_monoProd_a a b haa hab_ne hab_self w₀ hb0
        (List.finRange n) (List.nodup_finRange n)]
      rw [if_neg (fun h => not_le_of_gt hj (h j (List.mem_finRange j))), smul_zero]
  rw [Finset.sum_eq_single s₀ (fun s _ hss₀ => hzero_other s hss₀)
    (fun h => absurd (Finset.mem_univ s₀) h)] at happly
  rw [map_smul] at happly
  change c s₀ • listMonoProd (List.finRange n) b (fun i => (s₀ i).val)
    (monoProd a (fun i => (s₀ i).val) w₀) = 0 at happly
  rw [weyl_action_monoProd_b_on_monoProd_a a b haa hab_ne hab_self w₀ hb0
    (List.finRange n) (List.nodup_finRange n),
    if_pos (fun i _ => le_rfl)] at happly
  have hzero_exp : monoProd a (fun j => if j ∈ List.finRange n then (s₀ j).val - (s₀ j).val else (s₀ j).val) = 1 := by
    rw [monoProd_congr (e₂ := fun _ => 0) (fun j => by simp), monoProd_zero]
  rw [hzero_exp, Module.End.one_apply, smul_smul] at happly
  have hcoeff0 : c s₀ * ((List.finRange n).map (fun i =>
      (-1 : E) ^ (s₀ i).val * (((s₀ i).val).descFactorial (s₀ i).val : E))).prod = 0 :=
    (smul_eq_zero.mp happly).resolve_right hw₀
  have hprod_ne : ((List.finRange n).map (fun i =>
      (-1 : E) ^ (s₀ i).val * (((s₀ i).val).descFactorial (s₀ i).val : E))).prod ≠ 0 := by
    apply list_prod_ne_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [Nat.descFactorial_self]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    intro hfac0
    have hdvd : p ∣ ((s₀ i).val).factorial := (CharP.cast_eq_zero_iff E p _).mp hfac0
    exact (not_le_of_gt (s₀ i).isLt) (hp.dvd_factorial.mp hdvd)
  exact mul_ne_zero hs₀ hprod_ne hcoeff0

/-- Universal representation theorem for the Weyl algebra in prime characteristic `p`:
any `E`-algebra representation `ρ : WeylAlgebra E (Fin n) →ₐ[E] End_E(V)` with
`dim_E V = p ^ n` over an algebraically closed field `E` of characteristic `p`
maps the center into scalars and is surjective onto `End_E(V)`. -/
theorem weyl_rep_surjective {E V : Type*} [Field E] [IsAlgClosed E]
    {p : ℕ} [Fact p.Prime] [CharP E p] {n : ℕ}
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (hdim : Module.finrank E V = p ^ n)
    (ρ : WeylAlgebra E (Fin n) →ₐ[E] Module.End E V) :
    (∀ z ∈ Subalgebra.center E (WeylAlgebra E (Fin n)), ∃ c : E, ρ z = c • 1) ∧
    Function.Surjective ρ := by
  have hp : p.Prime := Fact.out
  have hV_nontriv : Nontrivial V := by
    rw [← Module.finrank_pos_iff (R := E), hdim]
    exact pow_pos hp.pos n
  have hcenter : ∀ z ∈ Subalgebra.center E (WeylAlgebra E (Fin n)), ∃ c : E, ρ z = c • 1 := by
    intro z hz
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ z)
    let W : Submodule E V := (ρ z).eigenspace c
    have hW_nontriv : Nontrivial W := by
      obtain ⟨v, hv_mem, hv0⟩ := hc.exists_hasEigenvector
      exact ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    have hinv : ∀ u : WeylAlgebra E (Fin n), ∀ w ∈ W, ρ u w ∈ W := by
      intro u w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have hcz : ρ z (ρ u w) = ρ u (ρ z w) := by
        change (ρ z * ρ u) w = (ρ u * ρ z) w
        rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp hz u).symm]
      rw [hcz, hw, map_smul]
    let a : Fin n → Module.End E W := fun i => (ρ (xGen E i)).restrict (hinv (xGen E i))
    let b : Fin n → Module.End E W := fun i => (ρ (yGen E i)).restrict (hinv (yGen E i))
    have hbb : ∀ i j, Commute (b i) (b j) := fun i j => by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      change (ρ (yGen E i) * ρ (yGen E j)) w = (ρ (yGen E j) * ρ (yGen E i)) w
      rw [← map_mul, ← map_mul, WeylAlgebra.of_inr_mul_comm]
    obtain ⟨w₀, lam, hw₀, hlam⟩ := exists_common_eigenvector b hbb
    let b' : Fin n → Module.End E W := fun i => b i - lam i • 1
    have haa : ∀ i j, Commute (a i) (a j) := fun i j => by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      change (ρ (xGen E i) * ρ (xGen E j)) w = (ρ (xGen E j) * ρ (xGen E i)) w
      rw [← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_comm]
    have hab_ne : ∀ {i j}, i ≠ j → Commute (a i) (b' j) := fun {i j} hij => by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      have hcomm : (ρ (xGen E i) * ρ (yGen E j)) w = (ρ (yGen E j) * ρ (xGen E i)) w := by
        rw [← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_of_inr_of_ne E hij]
      simp only [b', a, b, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, LinearMap.restrict_apply, map_sub, map_smul]
      change (ρ (xGen E i) * ρ (yGen E j)) w - lam j • ρ (xGen E i) w =
        (ρ (yGen E j) * ρ (xGen E i)) w - lam j • ρ (xGen E i) w
      rw [hcomm]
    have hab_self : ∀ i, a i * b' i = b' i * a i + 1 := fun i => by
      apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
      have hrel : (ρ (xGen E i) * ρ (yGen E i)) w = (ρ (yGen E i) * ρ (xGen E i)) w + w := by
        rw [← map_mul, WeylAlgebra.of_inl_mul_of_inr_self, map_add, map_mul, map_one]
        rfl
      simp only [b', a, b, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Module.End.one_apply, LinearMap.restrict_apply, map_sub, map_smul]
      change (ρ (xGen E i) * ρ (yGen E i)) w - lam i • ρ (xGen E i) w =
        (ρ (yGen E i) * ρ (xGen E i)) w - lam i • ρ (xGen E i) w + w
      rw [hrel]
      abel
    have hb'0 : ∀ i, b' i w₀ = 0 := fun i => by
      simp [b', hlam i]
    have hli := weyl_rep_linearIndependent (p := p) a b' haa hab_ne hab_self w₀ hw₀ hb'0
    have hcard_le : Fintype.card (Idx n p) ≤ Module.finrank E W := hli.fintype_card_le_finrank
    have hcard : Fintype.card (Idx n p) = p ^ n := by simp [Idx]
    have hle_V : Module.finrank E W ≤ Module.finrank E V := Submodule.finrank_le W
    have hfinrank_eq : Module.finrank E W = Module.finrank E V := le_antisymm hle_V (by omega)
    have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq hfinrank_eq
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro w
    have hwW : w ∈ W := hW_top ▸ trivial
    simpa using Module.End.mem_eigenspace_iff.mp hwW
  refine ⟨hcenter, ?_⟩
  -- Part 2: Prove surjectivity onto `Module.End E V` via explicit matrix units.
  have : CharP (Module.End E V) p := charP_moduleEnd p
  have hxp : ∀ i : Fin n, ∃ lam : E, (ρ (xGen E i) - lam • 1) ^ p = 0 := by
    intro i
    obtain ⟨c, hc⟩ := hcenter (xGen E i ^ p) (of_pow_p_mem_center E p (Sum.inl i))
    obtain ⟨lam, hlam⟩ := isAlgClosed_exists_pth_root p c
    refine ⟨lam, ?_⟩
    have hcomm : Commute (ρ (xGen E i)) (lam • (1 : Module.End E V)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Algebra.commutes lam (ρ (xGen E i))).symm
    rw [commute_sub_pow_prime p hcomm, ← map_pow, hc, smul_pow, one_pow, hlam, sub_self]
  have hyp : ∀ i : Fin n, ∃ mu : E, (ρ (yGen E i) - mu • 1) ^ p = 0 := by
    intro i
    obtain ⟨c, hc⟩ := hcenter (yGen E i ^ p) (of_pow_p_mem_center E p (Sum.inr i))
    obtain ⟨mu, hmu⟩ := isAlgClosed_exists_pth_root p c
    refine ⟨mu, ?_⟩
    have hcomm : Commute (ρ (yGen E i)) (mu • (1 : Module.End E V)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Algebra.commutes mu (ρ (yGen E i))).symm
    rw [commute_sub_pow_prime p hcomm, ← map_pow, hc, smul_pow, one_pow, hmu, sub_self]
  choose lam hlam using hxp
  choose mu hmu using hyp
  let a' : Fin n → Module.End E V := fun i => ρ (xGen E i) - lam i • 1
  let b' : Fin n → Module.End E V := fun i => ρ (yGen E i) - mu i • 1
  have ha'_mem : ∀ i, a' i ∈ ρ.range := fun i => by
    refine ⟨xGen E i - algebraMap E _ (lam i), ?_⟩
    simp [a', Algebra.algebraMap_eq_smul_one]
  have hb'_mem : ∀ i, b' i ∈ ρ.range := fun i => by
    refine ⟨yGen E i - algebraMap E _ (mu i), ?_⟩
    simp [b', Algebra.algebraMap_eq_smul_one]
  have haa' : ∀ i j, Commute (a' i) (a' j) := fun i j => by
    apply LinearMap.ext; intro w
    have hcomm : ρ (xGen E i) (ρ (xGen E j) w) = ρ (xGen E j) (ρ (xGen E i) w) := by
      change (ρ (xGen E i) * ρ (xGen E j)) w = (ρ (xGen E j) * ρ (xGen E i)) w
      rw [← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_comm]
    simp only [a', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, smul_sub]
    rw [hcomm, smul_comm]
    abel
  have hbb' : ∀ i j, Commute (b' i) (b' j) := fun i j => by
    apply LinearMap.ext; intro w
    have hcomm : ρ (yGen E i) (ρ (yGen E j) w) = ρ (yGen E j) (ρ (yGen E i) w) := by
      change (ρ (yGen E i) * ρ (yGen E j)) w = (ρ (yGen E j) * ρ (yGen E i)) w
      rw [← map_mul, ← map_mul, WeylAlgebra.of_inr_mul_comm]
    simp only [b', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, smul_sub]
    rw [hcomm, smul_comm]
    abel
  have hab'_ne : ∀ {i j}, i ≠ j → Commute (a' i) (b' j) := fun {i j} hij => by
    apply LinearMap.ext; intro w
    have hcomm : ρ (xGen E i) (ρ (yGen E j) w) = ρ (yGen E j) (ρ (xGen E i) w) := by
      change (ρ (xGen E i) * ρ (yGen E j)) w = (ρ (yGen E j) * ρ (xGen E i)) w
      rw [← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_of_inr_of_ne E hij]
    simp only [a', b', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_sub, map_smul, smul_sub]
    rw [hcomm, smul_comm]
    abel
  have hab'_self : ∀ i, a' i * b' i = b' i * a' i + 1 := fun i => by
    apply LinearMap.ext; intro w
    have hrel : ρ (xGen E i) (ρ (yGen E i) w) = ρ (yGen E i) (ρ (xGen E i) w) + w := by
      change (ρ (xGen E i) * ρ (yGen E i)) w = (ρ (yGen E i) * ρ (xGen E i)) w + w
      rw [← map_mul, WeylAlgebra.of_inl_mul_of_inr_self, map_add, map_mul, map_one]
      rfl
    simp only [a', b', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, smul_sub]
    rw [hrel, smul_comm]
    abel
  obtain ⟨w₀, nu, hw₀, hnu⟩ := exists_common_eigenvector b' hbb'
  have hb'0 : ∀ i, b' i w₀ = 0 := by
    intro i
    have hpow_eig : ∀ m : ℕ, (b' i ^ m) w₀ = (nu i ^ m) • w₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ', Module.End.mul_apply, ihm, map_smul, hnu i, smul_smul, pow_succ]
    have h0 : (nu i ^ p) • w₀ = 0 := by
      rw [← hpow_eig p, hmu i, LinearMap.zero_apply]
    have hnu0 : nu i = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hw₀)
    rw [hnu i, hnu0, zero_smul]
  let v : Idx n p → V := fun s => monoProd a' (fun i => (s i).val) w₀
  have hli : LinearIndependent E v :=
    weyl_rep_linearIndependent (p := p) a' b' haa' hab'_ne hab'_self w₀ hw₀ hb'0
  have hcard : Fintype.card (Idx n p) = Module.finrank E V := by
    rw [hdim]; simp [Idx]
  let B : Module.Basis (Idx n p) E V := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB_apply : ∀ s, B s = v s := fun s => by simp [B]
  -- Construct rank-1 projection `P₀` onto `v 0` inside `ρ.range`.
  let Q₀ : Module.End E V :=
    monoProd b' (fun _ => p - 1) * monoProd a' (fun _ => p - 1)
  have hmono_mem : ∀ (f : Fin n → Module.End E V), (∀ i, f i ∈ ρ.range) →
      ∀ e : Fin n → ℕ, monoProd f e ∈ ρ.range := by
    intro f hf e
    unfold monoProd
    induction List.finRange n with
    | nil => exact ρ.range.one_mem
    | cons i t ih =>
      rw [listMonoProd_cons]
      exact ρ.range.mul_mem (ρ.range.pow_mem (hf i) _) ih
  have hQ₀_mem : Q₀ ∈ ρ.range :=
    ρ.range.mul_mem (hmono_mem b' hb'_mem _) (hmono_mem a' ha'_mem _)
  let c₀ : E := ((List.finRange n).map (fun _ : Fin n => (-1 : E) ^ (p - 1) * ((p - 1).factorial : E))).prod
  have hc₀_ne : c₀ ≠ 0 := by
    apply list_prod_ne_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff E p _).mp h0
    exact (not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos)) (hp.dvd_factorial.mp hdvd)
  let zeroIdx : Idx n p := fun _ => ⟨0, hp.pos⟩
  have hQ₀_action : ∀ u : Idx n p, Q₀ (v u) = if u = zeroIdx then c₀ • w₀ else 0 := by
    intro u
    by_cases hu : u = zeroIdx
    · subst hu
      rw [if_pos rfl]
      have hv0 : v zeroIdx = w₀ := by
        simp [v, zeroIdx, monoProd_zero]
      rw [hv0]
      change listMonoProd (List.finRange n) b' (fun _ => p - 1) (monoProd a' (fun _ => p - 1) w₀) = _
      rw [weyl_action_monoProd_b_on_monoProd_a a' b' haa' hab'_ne hab'_self w₀ hb'0
        (List.finRange n) (List.nodup_finRange n),
        if_pos (fun _ _ => le_rfl)]
      have h1 : monoProd a' (fun j => if j ∈ List.finRange n then (p - 1) - (p - 1) else p - 1) = 1 := by
        rw [monoProd_congr (e₂ := fun _ => 0) (fun j => by simp), monoProd_zero]
      rw [h1, Module.End.one_apply]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      rw [Nat.descFactorial_self]
    · rw [if_neg hu]
      have hex : ∃ j : Fin n, 0 < (u j).val := by
        by_contra hall
        push Not at hall
        apply hu
        funext j
        exact Fin.ext (Nat.eq_zero_of_le_zero (hall j))
      obtain ⟨j, hj⟩ := hex
      have ha_zero : monoProd a' (fun _ => p - 1) (v u) = 0 := by
        change (monoProd a' (fun _ => p - 1) * monoProd a' (fun i => (u i).val)) w₀ = 0
        rw [← monoProd_add a' _ _ haa', monoProd_split a' _ j haa']
        have hge : p ≤ (p - 1) + (u j).val := by omega
        have hpow0 : a' j ^ ((p - 1) + (u j).val) = 0 := by
          rw [← Nat.add_sub_of_le hge, pow_add, hlam j, zero_mul]
        rw [hpow0, zero_mul, LinearMap.zero_apply]
      change monoProd b' (fun _ => p - 1) (monoProd a' (fun _ => p - 1) (v u)) = 0
      rw [ha_zero, map_zero]
  -- Construct every matrix unit `E_st` in `ρ.range`.
  have hunit_mem : ∀ s t : Idx n p,
      ∃ E_st : Module.End E V, E_st ∈ ρ.range ∧ ∀ u : Idx n p, E_st (v u) = if u = t then v s else 0 := by
    intro s t
    let ct : E := ((List.finRange n).map (fun i =>
      (-1 : E) ^ (t i).val * (((t i).val).factorial : E))).prod
    have hct_ne : ct ≠ 0 := by
      apply list_prod_ne_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff E p _).mp h0
      exact (not_le_of_gt (t i).isLt) (hp.dvd_factorial.mp hdvd)
    let E_st : Module.End E V :=
      (c₀ * ct)⁻¹ • (monoProd a' (fun i => (s i).val) * Q₀ * monoProd b' (fun i => (t i).val))
    refine ⟨E_st, ?_, ?_⟩
    · exact ρ.range.smul_mem
        (ρ.range.mul_mem (ρ.range.mul_mem (hmono_mem a' ha'_mem _) hQ₀_mem)
          (hmono_mem b' hb'_mem _)) _
    · intro u
      simp only [E_st, LinearMap.smul_apply, Module.End.mul_apply]
      change (c₀ * ct)⁻¹ • monoProd a' (fun i => (s i).val)
        (Q₀ (listMonoProd (List.finRange n) b' (fun i => (t i).val)
          (monoProd a' (fun i => (u i).val) w₀))) = _
      rw [weyl_action_monoProd_b_on_monoProd_a a' b' haa' hab'_ne hab'_self w₀ hb'0
        (List.finRange n) (List.nodup_finRange n)]
      by_cases hle : ∀ i ∈ List.finRange n, (t i).val ≤ (u i).val
      · rw [if_pos hle, map_smul, map_smul, smul_smul]
        let diff : Idx n p := fun i => ⟨(u i).val - (t i).val, lt_of_le_of_lt (Nat.sub_le _ _) (u i).isLt⟩
        have hdiff_eq : monoProd a' (fun j => if j ∈ List.finRange n then (u j).val - (t j).val else (u j).val) w₀ =
            v diff := by
          change monoProd a' _ w₀ = monoProd a' (fun i => (diff i).val) w₀
          congr 1; apply monoProd_congr; intro j; simp [diff]
        rw [hdiff_eq, hQ₀_action diff]
        by_cases hut : u = t
        · subst hut
          have hd0 : diff = zeroIdx := by
            funext i; exact Fin.ext (Nat.sub_self _)
          rw [if_pos hd0, if_pos rfl, map_smul, smul_smul]
          have hdesc : ((List.finRange n).map (fun i =>
              (-1 : E) ^ (u i).val * (((u i).val).descFactorial (u i).val : E))).prod = ct := by
            refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
            rw [Nat.descFactorial_self]
          rw [hdesc]
          have hinv : (c₀ * ct)⁻¹ * ct * c₀ = 1 := by
            field_simp [hc₀_ne, hct_ne]
          rw [hinv, one_smul]
        · have hdne : diff ≠ zeroIdx := by
            intro h0
            apply hut
            funext i
            have hi0 : (u i).val - (t i).val = 0 := congrArg (fun f => (f i).val) h0
            have hlei : (t i).val ≤ (u i).val := hle i (List.mem_finRange i)
            exact Fin.ext (by omega)
          rw [if_neg hdne, if_neg hut, map_zero, smul_zero]
      · have hut : u ≠ t := fun h => hle (fun i _ => h ▸ le_rfl)
        rw [if_neg hle, if_neg hut, map_zero, map_zero, smul_zero]
  choose E_mat hE_mem hE_act using hunit_mem
  intro T
  have hT_eq : T = ∑ s : Idx n p, ∑ t : Idx n p, (B.repr (T (v t)) s) • E_mat s t := by
    apply B.ext
    intro u
    rw [hB_apply u, LinearMap.sum_apply]
    simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, hE_act]
    have hsum : ∀ s : Idx n p,
        ∑ t : Idx n p, (B.repr (T (v t)) s) • (if u = t then v s else (0 : V)) =
          (B.repr (T (v u)) s) • v s := by
      intro s
      rw [Finset.sum_eq_single u]
      · simp
      · intro t _ htu; rw [if_neg (Ne.symm htu), smul_zero]
      · intro h; exact absurd (Finset.mem_univ u) h
    simp_rw [hsum]
    conv_lhs => rw [← B.sum_repr (T (v u))]
    refine Finset.sum_congr rfl fun s _ => by rw [hB_apply s]
  rw [hT_eq]
  exact ρ.range.sum_mem fun s _ => ρ.range.sum_mem fun t _ => ρ.range.smul_mem (hE_mem s t) _

/- ### Explicit Representation `π_β` of `WeylAlgebra E (Fin n)` on `Idx n p → E` -/

noncomputable def stdX (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n) :
    Module.End E (Idx n p → E) :=
  { toFun := fun f s =>
      if h : (s i).val + 1 < p then
        (((s i).val + 1 : ℕ) : E) * f (Function.update s i ⟨(s i).val + 1, h⟩)
      else 0
    map_add' := fun f g => by
      funext s; simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun c f => by
      funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

noncomputable def stdY (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n) :
    Module.End E (Idx n p → E) :=
  { toFun := fun f s =>
      if h : 0 < (s i).val then
        f (Function.update s i ⟨(s i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (s i).isLt⟩)
      else 0
    map_add' := fun f g => by
      funext s; simp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun c f => by
      funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

lemma stdX_apply (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n)
    (f : Idx n p → E) (s : Idx n p) :
    stdX E (p := p) i f s =
      if h : (s i).val + 1 < p then
        (((s i).val + 1 : ℕ) : E) * f (Function.update s i ⟨(s i).val + 1, h⟩)
      else 0 := rfl

lemma stdY_apply (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n)
    (f : Idx n p → E) (s : Idx n p) :
    stdY E (p := p) i f s =
      if 0 < (s i).val then
        f (Function.update s i ⟨(s i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (s i).isLt⟩)
      else 0 := rfl

lemma stdX_mul_comm (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i j : Fin n) :
    stdX E (p := p) i * stdX E (p := p) j = stdX E (p := p) j * stdX E (p := p) i := by
  by_cases hij : i = j
  · subst hij; rfl
  · apply LinearMap.ext; intro f; funext s
    simp only [Module.End.mul_apply, stdX_apply]
    by_cases hi : (s i).val + 1 < p <;> by_cases hj : (s j).val + 1 < p
    · simp only [hi, hj, dif_pos, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      rw [Function.update_comm hij]
      ring
    · simp [hi, hj, Function.update_of_ne (Ne.symm hij)]
    · simp [hi, hj, Function.update_of_ne hij]
    · simp [hi, hj]

lemma stdY_mul_comm (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i j : Fin n) :
    stdY E (p := p) i * stdY E (p := p) j = stdY E (p := p) j * stdY E (p := p) i := by
  by_cases hij : i = j
  · subst hij; rfl
  · apply LinearMap.ext; intro f; funext s
    simp only [Module.End.mul_apply, stdY_apply]
    by_cases hi : 0 < (s i).val <;> by_cases hj : 0 < (s j).val
    · simp only [hi, hj, ite_true, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      rw [Function.update_comm hij]
    · simp [hi, hj, Function.update_of_ne (Ne.symm hij)]
    · simp [hi, hj, Function.update_of_ne hij]
    · simp [hi, hj]

lemma stdX_stdY_comm_of_ne (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    stdX E (p := p) i * stdY E (p := p) j = stdY E (p := p) j * stdX E (p := p) i := by
  apply LinearMap.ext; intro f; funext s
  simp only [Module.End.mul_apply, stdX_apply, stdY_apply]
  by_cases hi : (s i).val + 1 < p <;> by_cases hj : 0 < (s j).val
  · simp only [hi, hj, dif_pos, ite_true, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
    rw [Function.update_comm hij]
  · simp [hi, hj, Function.update_of_ne (Ne.symm hij)]
  · simp [hi, hj, Function.update_of_ne hij]
  · simp [hi, hj]

lemma stdX_stdY_self (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] {n : ℕ} (i : Fin n) :
    stdX E (p := p) i * stdY E (p := p) i = stdY E (p := p) i * stdX E (p := p) i + 1 := by
  have hp : p.Prime := Fact.out
  apply LinearMap.ext; intro f; funext s
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
    Pi.add_apply, stdX_apply, stdY_apply]
  by_cases hhi : (s i).val + 1 < p
  · have hpos1 : 0 < (s i).val + 1 := Nat.succ_pos _
    have hupd1 : Function.update (Function.update s i ⟨(s i).val + 1, hhi⟩) i
        ⟨(s i).val + 1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hhi⟩ = s := by
      rw [Function.update_idem]
      have : (⟨(s i).val + 1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hhi⟩ : Fin p) = s i :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      rw [this, Function.update_eq_self]
    by_cases hlo : 0 < (s i).val
    · have hlt2 : (s i).val - 1 + 1 < p := by omega
      have hupd2 : Function.update (Function.update s i ⟨(s i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (s i).isLt⟩) i
          ⟨(s i).val - 1 + 1, hlt2⟩ = s := by
        rw [Function.update_idem]
        have : (⟨(s i).val - 1 + 1, hlt2⟩ : Fin p) = s i := Fin.ext (Nat.sub_add_cancel hlo)
        rw [this, Function.update_eq_self]
      simp only [hhi, hlo, hpos1, hlt2, dif_pos, ite_true, Function.update_self, hupd1, hupd2]
      have hcast : (((s i).val - 1 + 1 : ℕ) : E) = ((s i).val : E) := by
        rw [Nat.sub_add_cancel hlo]
      rw [hcast]
      push_cast
      ring
    · have hs0 : (s i).val = 0 := by omega
      rw [dif_pos hhi, if_neg hlo, zero_add]
      have h0s : (0 : Fin p) = s i := Fin.ext hs0.symm
      simp only [Function.update_self, hs0]
      simp [h0s]
  · have hsmax : (s i).val = p - 1 := by have := (s i).isLt; omega
    have hlo : 0 < (s i).val := by have := hp.two_le; omega
    have hlt2 : (s i).val - 1 + 1 < p := by omega
    have hupd2 : Function.update (Function.update s i ⟨(s i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (s i).isLt⟩) i
        ⟨(s i).val - 1 + 1, hlt2⟩ = s := by
      rw [Function.update_idem]
      have : (⟨(s i).val - 1 + 1, hlt2⟩ : Fin p) = s i := Fin.ext (Nat.sub_add_cancel hlo)
      rw [this, Function.update_eq_self]
    simp only [hhi, hlo, hlt2, dif_pos, dif_neg, ite_true, not_false_eq_true, Function.update_self, hupd2]
    have hcast : (((s i).val - 1 + 1 : ℕ) : E) = (-1 : E) := by
      rw [Nat.sub_add_cancel hlo, hsmax]
      have hp1 : ((p - 1 : ℕ) : E) + 1 = (p : E) := by
        have hnat : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
        conv_rhs => rw [← hnat]
        rw [Nat.cast_add, Nat.cast_one]
      rw [CharP.cast_eq_zero E p] at hp1
      exact eq_neg_of_add_eq_zero_left hp1
    rw [hcast]
    ring

lemma stdX_pow_p (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n) :
    stdX E (p := p) i ^ p = 0 := by
  have hpow : ∀ k : ℕ, ∀ f : Idx n p → E, ∀ s : Idx n p,
      p ≤ (s i).val + k → (stdX E (p := p) i ^ k) f s = 0 := by
    intro k
    induction k with
    | zero => intro f s hs; exfalso; exact not_le_of_gt (s i).isLt (by simpa using hs)
    | succ k ih =>
      intro f s hs
      rw [pow_succ', Module.End.mul_apply, stdX_apply]
      split_ifs with hlt
      · rw [ih f _ (by simp; omega), mul_zero]
      · rfl
  apply LinearMap.ext; intro f; funext s
  exact hpow p f s (Nat.le_add_left p _)

lemma stdY_pow_p (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] {n : ℕ} (i : Fin n) :
    stdY E (p := p) i ^ p = 0 := by
  have hpow : ∀ k : ℕ, ∀ f : Idx n p → E, ∀ s : Idx n p,
      (s i).val < k → (stdY E (p := p) i ^ k) f s = 0 := by
    intro k
    induction k with
    | zero => intro f s hs; omega
    | succ k ih =>
      intro f s hs
      rw [pow_succ', Module.End.mul_apply, stdY_apply]
      split_ifs with hpos
      · exact ih f _ (by simp; omega)
      · rfl
  apply LinearMap.ext; intro f; funext s
  exact hpow p f s (s i).isLt

/-- Explicit shifted representation `π_β : WeylAlgebra E (Fin n) →ₐ[E] End_E(Idx n p → E)`. -/
noncomputable def piRep (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] {n : ℕ}
    (β : (Fin n ⊕ Fin n) → E) :
    WeylAlgebra E (Fin n) →ₐ[E] Module.End E (Idx n p → E) :=
  weylLift
    (Sum.elim
      (fun i => stdX E (p := p) i + β (Sum.inl i) • 1)
      (fun i => stdY E (p := p) i + β (Sum.inr i) • 1))
    (fun i j => by
      have hcomm := stdX_mul_comm E (p := p) i j
      simp only [Sum.elim_inl, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        one_mul, mul_one, smul_add, smul_smul]
      rw [hcomm, mul_comm (β (Sum.inl i))]
      abel)
    (fun i j => by
      have hcomm := stdY_mul_comm E (p := p) i j
      simp only [Sum.elim_inr, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        one_mul, mul_one, smul_add, smul_smul]
      rw [hcomm, mul_comm (β (Sum.inr i))]
      abel)
    (fun {i j} hij => by
      have hcomm := stdX_stdY_comm_of_ne E (p := p) hij
      simp only [Sum.elim_inl, Sum.elim_inr, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
      rw [hcomm, mul_comm (β (Sum.inl i))]
      abel)
    (fun i => by
      have hrel := stdX_stdY_self E (p := p) i
      simp only [Sum.elim_inl, Sum.elim_inr, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
      rw [hrel, mul_comm (β (Sum.inl i))]
      abel)

lemma piRep_centerVal (E : Type*) [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] {n : ℕ}
    (β : (Fin n ⊕ Fin n) → E) (f : MvPolynomial (Fin n ⊕ Fin n) E) :
    piRep E (p := p) β (centerVal E p f) = (MvPolynomial.eval (fun v => (β v) ^ p) f) • 1 := by
  have hp : p.Prime := Fact.out
  have : Nontrivial (Idx n p → E) := by
    have : Nonempty (Idx n p) := ⟨fun _ => ⟨0, hp.pos⟩⟩
    exact Function.nontrivial
  have : CharP (Module.End E (Idx n p → E)) p := charP_moduleEnd p
  have hX : ∀ v : Fin n ⊕ Fin n,
      piRep E (p := p) β (centerVal E p (X v)) = ((β v) ^ p) • 1 := by
    intro v
    rw [centerVal_X, map_pow]
    cases v with
    | inl i =>
      have hval : piRep E (p := p) β (WeylAlgebra.of E (Sum.inl i)) =
          stdX E (p := p) i + β (Sum.inl i) • 1 := by simp [piRep]
      rw [hval]
      have hcomm : Commute (stdX E (p := p) i) (β (Sum.inl i) • (1 : Module.End E (Idx n p → E))) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (Algebra.commutes (β (Sum.inl i)) (stdX E (p := p) i)).symm
      rw [commute_add_pow_prime p hcomm, stdX_pow_p, zero_add, smul_pow, one_pow]
    | inr i =>
      have hval : piRep E (p := p) β (WeylAlgebra.of E (Sum.inr i)) =
          stdY E (p := p) i + β (Sum.inr i) • 1 := by simp [piRep]
      rw [hval]
      have hcomm : Commute (stdY E (p := p) i) (β (Sum.inr i) • (1 : Module.End E (Idx n p → E))) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (Algebra.commutes (β (Sum.inr i)) (stdY E (p := p) i)).symm
      rw [commute_add_pow_prime p hcomm, stdY_pow_p, zero_add, smul_pow, one_pow]
  let h₁ : MvPolynomial (Fin n ⊕ Fin n) E →ₐ[E] Module.End E (Idx n p → E) :=
    (piRep E (p := p) β).comp (centerVal E p)
  let h₂ : MvPolynomial (Fin n ⊕ Fin n) E →ₐ[E] Module.End E (Idx n p → E) :=
    (Algebra.ofId E (Module.End E (Idx n p → E))).comp (MvPolynomial.aeval (fun v => (β v) ^ p))
  have heq : h₁ = h₂ := MvPolynomial.algHom_ext fun v => by
    simp only [h₁, h₂, AlgHom.comp_apply, aeval_X, Algebra.ofId_apply]
    rw [hX v, Algebra.algebraMap_eq_smul_one]
  have hf := congrArg (fun g => g f) heq
  simpa [h₁, h₂, Algebra.algebraMap_eq_smul_one] using hf

lemma piRep_remBasis_linearIndependent (E : Type*) [Field E] [IsAlgClosed E]
    {p : ℕ} [Fact p.Prime] [CharP E p] {n : ℕ} (β : (Fin n ⊕ Fin n) → E) :
    LinearIndependent E (fun r : RemIdx n p => piRep E (p := p) β (remBasisElem E p r)) := by
  have hdimV : Module.finrank E (Idx n p → E) = p ^ n := by
    rw [Module.finrank_pi_fintype]
    simp [Idx]
  have hsurj : Function.Surjective (piRep E (p := p) β) :=
    (weyl_rep_surjective hdimV (piRep E (p := p) β)).2
  have hspan : Submodule.span E (Set.range (fun r : RemIdx n p =>
      piRep E (p := p) β (remBasisElem E p r))) = ⊤ := by
    rw [eq_top_iff]
    intro T _
    obtain ⟨a, rfl⟩ := hsurj T
    rw [remCoord_expand E p a, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [map_mul, piRep_centerVal, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hcard : Fintype.card (RemIdx n p) = Module.finrank E (Module.End E (Idx n p → E)) := by
    rw [Module.finrank_linearMap, hdimV]
    simp only [RemIdx, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
    rw [← pow_add, ← two_mul, mul_comm 2 n, pow_mul]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan.symm) hcard

/- ## Section 6: Center Preservation and Bijectivity Lift in Characteristic p -/

lemma isAlgClosed_infinite (E : Type*) [Field E] [IsAlgClosed E] : Infinite E := by
  by_contra hfin
  have : Finite E := not_infinite_iff_finite.mp hfin
  let _ : Fintype E := Fintype.ofFinite E
  let P : Polynomial E := (∏ a : E, (Polynomial.X - Polynomial.C a)) + 1
  have hdeg_prod : (∏ a : E, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card E := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp
  have hcard_pos : 0 < Fintype.card E := Fintype.card_pos
  have hdeg_P : P.natDegree = Fintype.card E := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg_prod
    · rw [Polynomial.natDegree_one, hdeg_prod]
      exact hcard_pos
  have hP_deg : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg_P; omega),
      hdeg_P]
    exact_mod_cast hcard_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hP_deg
  rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod] at hx
  have h0 : ∏ a : E, Polynomial.eval x (Polynomial.X - Polynomial.C a) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ x) (by simp)
  rw [h0, zero_add] at hx
  exact one_ne_zero hx

lemma eval_eval₂Hom_update {E : Type*} [Field E] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ) (α : σ → E) (t : E) (g : MvPolynomial σ E) :
    MvPolynomial.eval (Function.update α v t) g =
      Polynomial.eval t
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun u => if u = v then Polynomial.X else Polynomial.C (α u)) g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial μ c =>
    simp only [MvPolynomial.eval_monomial, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_monomial, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]

lemma mvPoly_eq_C_of_eval_ne_zero {E : Type*} [Field E] [IsAlgClosed E]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ E) (h : ∀ α : σ → E, MvPolynomial.eval α f ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ f = C c := by
  have : Infinite E := isAlgClosed_infinite E
  have hconst : ∀ μ ∈ f.support, μ = 0 := by
    intro μ₀ hμ₀
    by_contra hμ₀_ne
    have hex_v : ∃ v : σ, 0 < μ₀ v := by
      by_contra hall; push Not at hall
      exact hμ₀_ne (Finsupp.ext fun v => Nat.eq_zero_of_le_zero (hall v))
    obtain ⟨v, hv⟩ := hex_v
    have hne : f.support.Nonempty := ⟨μ₀, hμ₀⟩
    obtain ⟨μmax, hμmax, hmax⟩ := Finset.exists_max_image f.support (fun μ => μ v) hne
    set m := μmax v
    have hm_pos : 0 < m := lt_of_lt_of_le hv (hmax μ₀ hμ₀)
    let g_m : MvPolynomial σ E :=
      ∑ μ ∈ f.support.filter (fun μ => μ v = m), monomial (μ - Finsupp.single v m) (coeff μ f)
    have hgm_ne : g_m ≠ 0 := by
      intro h0
      have hcoeff := congrArg (coeff (μmax - Finsupp.single v m)) h0
      rw [coeff_zero, coeff_sum] at hcoeff
      rw [Finset.sum_eq_single μmax] at hcoeff
      · rw [coeff_monomial, if_pos rfl] at hcoeff
        exact mem_support_iff.mp hμmax hcoeff
      · intro μ hμ hne'
        rw [Finset.mem_filter] at hμ
        rw [coeff_monomial, if_neg]
        intro hEq
        apply hne'
        ext u
        by_cases huv : u = v
        · subst huv; exact hμ.2
        · have hu := congrArg (fun τ => τ u) hEq
          simpa [huv] using hu
      · intro hnot
        have hmem : μmax ∈ f.support.filter (fun μ => μ v = m) :=
          Finset.mem_filter.mpr ⟨hμmax, rfl⟩
        exact absurd hmem hnot
    have hex_α : ∃ α : σ → E, MvPolynomial.eval α g_m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hgm_ne (MvPolynomial.funext fun α => by simpa using hall α)
    obtain ⟨α, hα⟩ := hex_α
    let q : Polynomial E :=
      MvPolynomial.eval₂Hom Polynomial.C
        (fun u => if u = v then Polynomial.X else Polynomial.C (α u)) f
    have hq_coeff : q.coeff m = MvPolynomial.eval α g_m := by
      change (MvPolynomial.eval₂Hom Polynomial.C
        (fun u => if u = v then Polynomial.X else Polynomial.C (α u)) f).coeff m = _
      conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
      simp only [g_m, map_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      have hprod : μ.prod (fun u k => (if u = v then (Polynomial.X : Polynomial E) else Polynomial.C (α u)) ^ k) =
          Polynomial.C ((μ - Finsupp.single v (μ v)).prod (fun u k => α u ^ k)) * Polynomial.X ^ (μ v) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        simp only [ite_true, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_self, pow_zero, one_mul]
        rw [mul_comm, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun u hu => ?_
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        simp [huv, Polynomial.C_pow]
      rw [hprod, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hμm : μ v = m
      · rw [if_pos hμm.symm, if_pos hμm, MvPolynomial.eval_monomial, hμm]
      · rw [if_neg (Ne.symm hμm), if_neg hμm]
    have hq_ne : q ≠ 0 := fun h0 => hα (by rw [← hq_coeff, h0, Polynomial.coeff_zero])
    have hq_deg : q.degree ≠ 0 := by
      have hm_le : m ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (hq_coeff.symm ▸ hα)
      rw [Polynomial.degree_eq_natDegree hq_ne]
      exact_mod_cast (lt_of_lt_of_le hm_pos hm_le).ne'
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q hq_deg
    exact h (Function.update α v t) ((eval_eval₂Hom_update v α t f).trans ht)
  let c := coeff 0 f
  have hf_eq : f = C c := by
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp [c]
    · rw [coeff_C, if_neg (Ne.symm hμ)]
      by_contra hne
      exact hμ (hconst μ (mem_support_iff.mpr hne))
  have hc_ne : c ≠ 0 := by
    have h0 := h (fun _ => 0)
    rw [hf_eq, eval_C] at h0
    exact h0
  exact ⟨c, hc_ne, hf_eq⟩

/-- Every endomorphism of `WeylAlgebra k (Fin n)` in prime characteristic `p` preserves the center. -/
theorem weyl_end_preserves_center {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (φ : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin n))
    (z : WeylAlgebra k (Fin n)) (hz : z ∈ Subalgebra.center k (WeylAlgebra k (Fin n))) :
    φ z ∈ Subalgebra.center k (WeylAlgebra k (Fin n)) := by
  let E := AlgebraicClosure k
  let ι : k →+* E := algebraMap k E
  have : CharP E p := (RingHom.charP_iff_charP ι p).mp inferInstance
  have : Infinite E := isAlgClosed_infinite E
  let φE := weylBaseChange ι φ
  have hzE : weylMap ι z ∈ Subalgebra.center E (WeylAlgebra E (Fin n)) := by
    obtain ⟨f, hf⟩ := centerEmb_surjective k p ⟨z, hz⟩
    have hzf : z = centerVal k p f := (congrArg Subtype.val hf).symm
    rw [hzf, weylMap_centerVal]
    exact centerVal_mem_center E p _
  have hcommE : ∀ u : WeylAlgebra E (Fin n), φE (weylMap ι z) * u - u * φE (weylMap ι z) = 0 := by
    intro u
    set d := φE (weylMap ι z) * u - u * φE (weylMap ι z)
    have hdimV : Module.finrank E (Idx n p → E) = p ^ n := by
      rw [Module.finrank_pi_fintype]; simp [Idx]
    have hpi_zero : ∀ β : (Fin n ⊕ Fin n) → E, piRep E (p := p) β d = 0 := by
      intro β
      have hsc := (weyl_rep_surjective hdimV ((piRep E (p := p) β).comp φE)).1 (weylMap ι z) hzE
      obtain ⟨c, hc⟩ := hsc
      change piRep E (p := p) β (φE (weylMap ι z) * u - u * φE (weylMap ι z)) = 0
      rw [map_sub, map_mul, map_mul]
      change ((piRep E (p := p) β).comp φE) (weylMap ι z) * piRep E (p := p) β u -
        piRep E (p := p) β u * ((piRep E (p := p) β).comp φE) (weylMap ι z) = 0
      rw [hc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
    have hcoord0 : ∀ r : RemIdx n p, remCoord E p r d = 0 := by
      intro r
      apply MvPolynomial.funext
      intro α
      rw [map_zero]
      have hex_β : ∃ β : (Fin n ⊕ Fin n) → E, ∀ v, (β v) ^ p = α v := by
        choose β hβ using fun v => isAlgClosed_exists_pth_root p (α v)
        exact ⟨β, hβ⟩
      obtain ⟨β, hβ⟩ := hex_β
      have h0 := hpi_zero β
      rw [remCoord_expand E p d, map_sum] at h0
      have hlin : ∑ s : RemIdx n p,
          (MvPolynomial.eval α (remCoord E p s d)) • piRep E (p := p) β (remBasisElem E p s) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, piRep_centerVal, smul_mul_assoc, one_mul]
        congr 1
        exact congrArg (fun f => MvPolynomial.eval f (remCoord E p s d)) (funext hβ).symm
      exact Fintype.linearIndependent_iff.mp (piRep_remBasis_linearIndependent E β) _ hlin r
    rw [remCoord_expand E p d]
    exact Finset.sum_eq_zero fun r _ => by rw [hcoord0 r, map_zero, zero_mul]
  rw [Subalgebra.mem_center_iff]
  intro u
  symm
  apply sub_eq_zero.mp
  apply weylMap_injective ι.injective
  rw [map_zero, map_sub, map_mul, map_mul, weylMap_end]
  exact hcommE (weylMap ι u)

/-- The induced polynomial endomorphism on the center `Z(A_n(k)) ≅ k[X_1, ..., X_{2n}]`. -/
noncomputable def centerEnd {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (φ : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin n)) :
    MvPolynomial (Fin n ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin n) k :=
  (centerEquiv k p).symm.toAlgHom.comp
    ({ toFun := fun z => ⟨φ z.1, weyl_end_preserves_center φ z.1 z.2⟩
       map_one' := Subtype.ext (map_one φ)
       map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1)
       map_zero' := Subtype.ext (map_zero φ)
       map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
       commutes' := fun r => Subtype.ext (φ.commutes r) } :
      Subalgebra.center k (WeylAlgebra k (Fin n)) →ₐ[k] Subalgebra.center k (WeylAlgebra k (Fin n)))
    |>.comp (centerEquiv k p).toAlgHom

lemma centerVal_centerEnd {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (φ : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin n))
    (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    centerVal k p (centerEnd φ f) = φ (centerVal k p f) := by
  have h := (centerEquiv k p).apply_symm_apply
    ⟨φ (centerVal k p f), weyl_end_preserves_center φ _ (centerVal_mem_center k p f)⟩
  exact congrArg Subtype.val h

lemma centerEnd_totalDegree_X_le {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (φ : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin n)) (v : Fin n ⊕ Fin n) :
    (centerEnd φ (X v)).totalDegree ≤ weylDeg (φ (WeylAlgebra.of k v)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 : p * (centerEnd φ (X v)).totalDegree = p * weylDeg (φ (WeylAlgebra.of k v)) := by
    rw [← weylDeg_centerVal k p, centerVal_centerEnd, centerVal_X, map_pow, weylDeg_pow _ hp]
  exact le_of_eq (Nat.eq_of_mul_eq_mul_left hp h1)

/-- Bijectivity lift in prime characteristic `p`: if `centerEnd φ` is bijective, then `φ` is bijective. -/
theorem weyl_bijective_of_centerEnd_bijective {k : Type*} [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (φ : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin n))
    (hψ : Function.Bijective (centerEnd φ)) :
    Function.Bijective φ := by
  let P := MvPolynomial (Fin n ⊕ Fin n) k
  let N : Matrix (RemIdx n p) (RemIdx n p) P :=
    fun s r => remCoord k p s (φ (remBasisElem k p r))
  let E := AlgebraicClosure k
  let ι : k →+* E := algebraMap k E
  have : CharP E p := (RingHom.charP_iff_charP ι p).mp inferInstance
  let φE := weylBaseChange ι φ
  have hdet_const_E : ∃ cE : E, cE ≠ 0 ∧ MvPolynomial.map ι N.det = C cE := by
    apply mvPoly_eq_C_of_eval_ne_zero
    intro γ
    choose β hβ using fun v => isAlgClosed_exists_pth_root p (γ v)
    have hdimV : Module.finrank E (Idx n p → E) = p ^ n := by
      rw [Module.finrank_pi_fintype]; simp [Idx]
    have hrep := weyl_rep_surjective hdimV ((piRep E (p := p) β).comp φE)
    let ev : P →+* E := (MvPolynomial.eval γ).comp (MvPolynomial.map ι)
    let NE : Matrix (RemIdx n p) (RemIdx n p) E := N.map ev
    have hdet_eq : MvPolynomial.eval γ (MvPolynomial.map ι N.det) = NE.det := by
      change ev N.det = (ev.mapMatrix N).det
      exact RingHom.map_det ev N
    rw [hdet_eq]
    have hNE_surj : Function.Surjective NE.mulVec := by
      have hli := piRep_remBasis_linearIndependent E β
      have hcard : Fintype.card (RemIdx n p) = Module.finrank E (Module.End E (Idx n p → E)) := by
        rw [Module.finrank_linearMap, hdimV]
        simp only [RemIdx, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
        rw [← pow_add, ← two_mul, mul_comm 2 n, pow_mul]
      let B : Module.Basis (RemIdx n p) E (Module.End E (Idx n p → E)) :=
        basisOfLinearIndependentOfCardEqFinrank hli hcard
      intro y
      let T : Module.End E (Idx n p → E) := ∑ s : RemIdx n p, y s • B s
      obtain ⟨a, ha⟩ := hrep.2 T
      have hφE_rem : ∀ r : RemIdx n p,
          piRep E (p := p) β (φE (remBasisElem E p r)) =
            ∑ s : RemIdx n p, NE s r • B s := by
        intro r
        have hrem_r : weylMap ι (remBasisElem k p r) = remBasisElem E p r :=
          weylMap_pbwMonomial ι (remToFinsupp r)
        have hmap : φE (remBasisElem E p r) = weylMap ι (φ (remBasisElem k p r)) := by
          rw [← hrem_r, ← weylMap_end]
        rw [hmap, remCoord_expand k p (φ (remBasisElem k p r)), map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hrem_s : weylMap ι (remBasisElem k p s) = remBasisElem E p s :=
          weylMap_pbwMonomial ι (remToFinsupp s)
        rw [map_mul, weylMap_centerVal, hrem_s, map_mul, piRep_centerVal,
          smul_mul_assoc, one_mul]
        have hβγ : (fun v => (β v) ^ p) = γ := funext hβ
        rw [hβγ]
        simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank, NE, Matrix.map_apply]
        rfl
      let c : RemIdx n p → E := fun r =>
        Classical.choose (hrep.1 (centerVal E p (remCoord E p r a)) (centerVal_mem_center E p _))
      have hc : ∀ r, ((piRep E (p := p) β).comp φE) (centerVal E p (remCoord E p r a)) = c r • 1 :=
        fun r => Classical.choose_spec (hrep.1 _ (centerVal_mem_center E p _))
      refine ⟨c, ?_⟩
      have hT_c : T = ∑ s : RemIdx n p, (NE.mulVec c s) • B s := by
        rw [← ha, remCoord_expand E p a, map_sum]
        have h1 : ∑ r : RemIdx n p,
            ((piRep E (p := p) β).comp φE) (centerVal E p (remCoord E p r a) * remBasisElem E p r) =
            ∑ r : RemIdx n p, c r • (∑ s : RemIdx n p, NE s r • B s) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, hc r, smul_mul_assoc, one_mul]
          exact congrArg (c r • ·) (hφE_rem r)
        rw [h1]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      funext s
      have heq_s := congrArg (fun M => B.repr M s) (hT_c.symm)
      simp only [T, map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at heq_s
      exact heq_s
    have hunit : IsUnit NE := Matrix.mulVec_surjective_iff_isUnit.mp hNE_surj
    exact (Matrix.isUnit_iff_isUnit_det NE).mp hunit |>.ne_zero
  obtain ⟨cE, hcE0, hmap_eq⟩ := hdet_const_E
  have hdet_eq : N.det = C (coeff 0 N.det) := by
    ext μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · rw [coeff_C, if_neg (Ne.symm hμ)]
      apply ι.injective
      rw [map_zero, ← coeff_map, hmap_eq, coeff_C, if_neg (Ne.symm hμ)]
  have hc0 : coeff 0 N.det ≠ 0 := by
    intro h0
    apply hcE0
    have h := congrArg (coeff 0) hmap_eq
    rw [coeff_map, h0, map_zero, coeff_C, if_pos rfl] at h
    exact h.symm
  have hdet_unit : IsUnit N.det := by
    rw [hdet_eq]
    exact (isUnit_iff_ne_zero.mpr hc0).map C
  have hN_unit : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr hdet_unit
  have hφ_coord : ∀ a : WeylAlgebra k (Fin n), ∀ s : RemIdx n p,
      remCoord k p s (φ a) = N.mulVec (fun r => centerEnd φ (remCoord k p r a)) s := by
    intro a s
    have hexp : φ a = ∑ s' : RemIdx n p,
        centerVal k p (N.mulVec (fun r => centerEnd φ (remCoord k p r a)) s') * remBasisElem k p s' := by
      conv_lhs => rw [remCoord_expand k p a, map_sum]
      have h1 : ∑ r : RemIdx n p, φ (centerVal k p (remCoord k p r a) * remBasisElem k p r) =
          ∑ r : RemIdx n p, ∑ s' : RemIdx n p,
            centerVal k p (centerEnd φ (remCoord k p r a) * N s' r) * remBasisElem k p s' := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, ← centerVal_centerEnd]
        conv_lhs => rw [remCoord_expand k p (φ (remBasisElem k p r))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [← Finset.sum_mul, ← map_sum]
      congr 2
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hexp, remCoord_unique]
  obtain ⟨uN, huN⟩ := hN_unit
  let M : Matrix (RemIdx n p) (RemIdx n p) P := ↑uN⁻¹
  have hMN : M * N = 1 := by
    show (↑uN⁻¹ : Matrix (RemIdx n p) (RemIdx n p) P) * N = 1
    rw [← huN]
    exact Units.inv_mul uN
  have hNM : N * M = 1 := by
    show N * (↑uN⁻¹ : Matrix (RemIdx n p) (RemIdx n p) P) = 1
    rw [← huN]
    exact Units.mul_inv uN
  constructor
  · intro a b hab
    have hcoord : ∀ s, remCoord k p s (φ a) = remCoord k p s (φ b) := fun s => by rw [hab]
    have hmul : N.mulVec (fun r => centerEnd φ (remCoord k p r a)) =
        N.mulVec (fun r => centerEnd φ (remCoord k p r b)) := by
      funext s; rw [← hφ_coord a s, ← hφ_coord b s, hcoord s]
    have hψ_eq : (fun r => centerEnd φ (remCoord k p r a)) =
        (fun r => centerEnd φ (remCoord k p r b)) := by
      have h1 := congrArg M.mulVec hmul
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    rw [remCoord_expand k p a, remCoord_expand k p b]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hψ.1 (congrFun hψ_eq r)]
  · intro b
    let d : RemIdx n p → P := M.mulVec (fun s => remCoord k p s b)
    have hex_c : ∀ r, ∃ c : P, centerEnd φ c = d r := fun r => hψ.2 (d r)
    choose c hc using hex_c
    refine ⟨∑ r : RemIdx n p, centerVal k p (c r) * remBasisElem k p r, ?_⟩
    rw [remCoord_expand k p (φ _), remCoord_expand k p b]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hφ_coord]
    congr 2
    have hc_eq : (fun r => centerEnd φ (remCoord k p r (∑ t : RemIdx n p, centerVal k p (c t) * remBasisElem k p t))) = d := by
      funext r; rw [remCoord_unique, hc r]
    rw [hc_eq]
    have h1 : N.mulVec d = fun s => remCoord k p s b := by
      show N.mulVec (M.mulVec (fun s => remCoord k p s b)) = _
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    exact congrFun h1 s

/-- Degree bound for the inverse of `φ` in characteristic `p` from the inverse degree of `centerEnd φ`. -/
lemma weylDeg_preimage_le_of_centerEnd_inv {k : Type*} [Field k]
    {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}
    (φ : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin n))
    (χ : MvPolynomial (Fin n ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin n) k)
    (hleft : ∀ v, χ (centerEnd φ (X v)) = X v)
    (hright : ∀ v, centerEnd φ (χ (X v)) = X v)
    (v : Fin n ⊕ Fin n) :
    ∃ u : WeylAlgebra k (Fin n), φ u = WeylAlgebra.of k v ∧ weylDeg u ≤ (χ (X v)).totalDegree := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hψ_bij : Function.Bijective (centerEnd φ) := by
    have h1 : χ.comp (centerEnd φ) = AlgHom.id k _ := MvPolynomial.algHom_ext hleft
    have h2 : (centerEnd φ).comp χ = AlgHom.id k _ := MvPolynomial.algHom_ext hright
    exact ⟨Function.LeftInverse.injective (fun f => congrArg (fun g => g f) h1),
      Function.RightInverse.surjective (fun f => congrArg (fun g => g f) h2)⟩
  have hφ_bij := weyl_bijective_of_centerEnd_bijective φ hψ_bij
  obtain ⟨u, hu⟩ := hφ_bij.2 (WeylAlgebra.of k v)
  refine ⟨u, hu, ?_⟩
  have hpow : φ (u ^ p) = φ (centerVal k p (χ (X v))) := by
    rw [map_pow, hu, ← centerVal_centerEnd, hright v, centerVal_X]
  have hup : u ^ p = centerVal k p (χ (X v)) := hφ_bij.1 hpow
  have hdeg : p * weylDeg u = p * (χ (X v)).totalDegree := by
    rw [← weylDeg_pow u hp, hup, weylDeg_centerVal k p]
  exact le_of_eq (Nat.eq_of_mul_eq_mul_left hp hdeg)

/- ## Section 7: Mod-p Poisson Bracket Transfer and Specialization -/

lemma pow_mul_pow_comm_one {A : Type*} [Ring A] {a b : A} (h : a * b = b * a + 1) :
    ∀ k l : ℕ, a ^ k * b ^ l =
      ∑ r ∈ Finset.range (k + 1),
        ((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * a ^ (k - r) := by
  intro k
  induction k with
  | zero =>
    intro l
    simp
  | succ k ih =>
    intro l
    rw [pow_succ', mul_assoc, ih l, Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range (k + 1),
        a * (((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * a ^ (k - r)) =
        ((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * a ^ (k + 1 - r) +
        (((r + 1).factorial * k.choose r * l.choose (r + 1) : ℕ) : A) *
          b ^ (l - (r + 1)) * a ^ (k + 1 - (r + 1)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hcomm_nat : a * ((r.factorial * k.choose r * l.choose r : ℕ) : A) =
          ((r.factorial * k.choose r * l.choose r : ℕ) : A) * a := (Nat.cast_comm _ a).symm
      calc a * (((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * a ^ (k - r))
          = (a * ((r.factorial * k.choose r * l.choose r : ℕ) : A)) * b ^ (l - r) * a ^ (k - r) := by
            simp only [mul_assoc]
        _ = ((r.factorial * k.choose r * l.choose r : ℕ) : A) * (a * b ^ (l - r)) * a ^ (k - r) := by
            rw [hcomm_nat]; simp only [mul_assoc]
        _ = ((r.factorial * k.choose r * l.choose r : ℕ) : A) *
            (b ^ (l - r) * a + ((l - r : ℕ) : A) * b ^ (l - r - 1)) * a ^ (k - r) := by
            rw [comm_pow_right h (l - r)]
        _ = ((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * (a * a ^ (k - r)) +
            ((r.factorial * k.choose r * l.choose r : ℕ) : A) * ((l - r : ℕ) : A) *
              b ^ (l - (r + 1)) * a ^ (k - r) := by
            rw [mul_add, add_mul, Nat.sub_sub]
            simp only [mul_assoc]
        _ = ((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * a ^ (k + 1 - r) +
            (((r + 1).factorial * k.choose r * l.choose (r + 1) : ℕ) : A) *
              b ^ (l - (r + 1)) * a ^ (k + 1 - (r + 1)) := by
            have hpow : a * a ^ (k - r) = a ^ (k + 1 - r) := by
              rw [← pow_succ', show k - r + 1 = k + 1 - r by omega]
            have hcoeff : ((r.factorial * k.choose r * l.choose r : ℕ) : A) * ((l - r : ℕ) : A) =
                (((r + 1).factorial * k.choose r * l.choose (r + 1) : ℕ) : A) := by
              rw [← Nat.cast_mul]
              congr 1
              have hch := Nat.choose_succ_right_eq l r
              rw [Nat.factorial_succ]
              calc r.factorial * k.choose r * l.choose r * (l - r)
                  = r.factorial * k.choose r * (l.choose r * (l - r)) := by ring
                _ = r.factorial * k.choose r * (l.choose (r + 1) * (r + 1)) := by rw [← hch]
                _ = (r + 1) * r.factorial * k.choose r * l.choose (r + 1) := by ring
            have hsub : k + 1 - (r + 1) = k - r := Nat.succ_sub_succ k r
            rw [hpow, hcoeff, hsub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Re-index RHS sum over `range (k + 2)` via `sum_range_succ'` and `Nat.choose_succ_succ`.
    symm
    rw [Finset.sum_range_succ']
    have hsplit : ∀ r ∈ Finset.range (k + 1),
        (((r + 1).factorial * (k + 1).choose (r + 1) * l.choose (r + 1) : ℕ) : A) *
          b ^ (l - (r + 1)) * a ^ (k + 1 - (r + 1)) =
        (((r + 1).factorial * k.choose (r + 1) * l.choose (r + 1) : ℕ) : A) *
          b ^ (l - (r + 1)) * a ^ (k + 1 - (r + 1)) +
        (((r + 1).factorial * k.choose r * l.choose (r + 1) : ℕ) : A) *
          b ^ (l - (r + 1)) * a ^ (k + 1 - (r + 1)) := by
      intro r _
      rw [Nat.choose_succ_succ k r]
      have hnat : (r + 1).factorial * (k.choose r + k.choose (r + 1)) * l.choose (r + 1) =
          (r + 1).factorial * k.choose (r + 1) * l.choose (r + 1) +
          (r + 1).factorial * k.choose r * l.choose (r + 1) := by ring
      rw [hnat, Nat.cast_add, add_mul, add_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_right_comm]
    congr 1
    -- Combine the `r = 0` term with the shifted `r + 1` sum (whose top term `k.choose (k+1)` is 0).
    have hfirst : (∑ x ∈ Finset.range (k + 1),
        (((x + 1).factorial * k.choose (x + 1) * l.choose (x + 1) : ℕ) : A) *
          b ^ (l - (x + 1)) * a ^ (k + 1 - (x + 1))) +
        (((0 : ℕ).factorial * (k + 1).choose 0 * l.choose 0 : ℕ) : A) *
          b ^ (l - 0) * a ^ (k + 1 - 0) =
        ∑ r ∈ Finset.range (k + 2),
          ((r.factorial * k.choose r * l.choose r : ℕ) : A) * b ^ (l - r) * a ^ (k + 1 - r) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    rw [hfirst, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp

lemma weyl_comm_pow_p_self {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime] {n : ℕ} (i : Fin n) :
    ∃ U : WeylAlgebra S (Fin n),
      xGen S i ^ p * yGen S i ^ p - yGen S i ^ p * xGen S i ^ p = (p : S) • U ∧
      ∀ (F : Type*) [Field F] [CharP F p] (π : S →+* F), weylMap π U = -1 := by
  have hp : p.Prime := Fact.out
  let U : WeylAlgebra S (Fin n) :=
    (∑ r ∈ Finset.Ico 1 p,
      ((r.factorial * (p.choose r / p) * p.choose r : ℕ) : S) •
        (yGen S i ^ (p - r) * xGen S i ^ (p - r))) +
      (((p - 1).factorial : ℕ) : S) • 1
  refine ⟨U, ?_, ?_⟩
  · have hexp := pow_mul_pow_comm_one (WeylAlgebra.of_inl_mul_of_inr_self S i) p p
    rw [Finset.sum_range_succ] at hexp
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
    have hsplit_range : ∑ r ∈ Finset.range p,
        ((r.factorial * p.choose r * p.choose r : ℕ) : WeylAlgebra S (Fin n)) *
          yGen S i ^ (p - r) * xGen S i ^ (p - r) =
        yGen S i ^ p * xGen S i ^ p +
        ∑ r ∈ Finset.Ico 1 p,
          ((r.factorial * p.choose r * p.choose r : ℕ) : WeylAlgebra S (Fin n)) *
            yGen S i ^ (p - r) * xGen S i ^ (p - r) := by
      have hdisj : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdisj, Finset.sum_insert (by simp)]
      simp
    rw [hsplit_range] at hexp
    have hsub : xGen S i ^ p * yGen S i ^ p - yGen S i ^ p * xGen S i ^ p =
        (∑ r ∈ Finset.Ico 1 p,
          ((r.factorial * p.choose r * p.choose r : ℕ) : WeylAlgebra S (Fin n)) *
            yGen S i ^ (p - r) * xGen S i ^ (p - r)) +
        ((p.factorial : ℕ) : WeylAlgebra S (Fin n)) := by
      rw [hexp]
      simp only [Nat.choose_self, mul_one, Nat.sub_self, pow_zero]
      abel
    rw [hsub]
    simp only [U, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have hdvd : p ∣ p.choose r := hp.dvd_choose_self (by omega) hr.2
      rw [Algebra.smul_def, map_mul, map_natCast, map_natCast, ← Nat.cast_mul, mul_assoc]
      congr 1
      congr 1
      have hmul : p * (r.factorial * (p.choose r / p) * p.choose r) =
          r.factorial * p.choose r * p.choose r := by
        calc p * (r.factorial * (p.choose r / p) * p.choose r)
            = r.factorial * (p * (p.choose r / p)) * p.choose r := by ring
          _ = r.factorial * p.choose r * p.choose r := by rw [Nat.mul_div_cancel' hdvd]
      exact hmul.symm
    · rw [Algebra.smul_def, mul_one, map_mul, map_natCast, map_natCast, ← Nat.cast_mul,
        Nat.mul_factorial_pred hp.ne_zero]
  · intro F _ _ π
    simp only [U, map_add, map_sum, weylMap_smul, map_one, map_natCast]
    have hsum0 : ∑ r ∈ Finset.Ico 1 p,
        ((r.factorial * (p.choose r / p) * p.choose r : ℕ) : F) •
          weylMap π (yGen S i ^ (p - r) * xGen S i ^ (p - r)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have hdvd : p ∣ p.choose r := hp.dvd_choose_self (by omega) hr.2
      have h0 : ((p.choose r : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr hdvd
      rw [Nat.cast_mul, h0, mul_zero, zero_smul]
    rw [hsum0, zero_add]
    have hwilson : (((p - 1).factorial : ℕ) : F) = -1 := by
      have hw := congrArg (ZMod.castHom (dvd_refl p) F) (ZMod.wilsons_lemma p)
      rw [map_natCast, map_neg, map_one] at hw
      exact hw
    rw [hwilson, neg_smul, one_smul]

/- ### Poisson Bracket Bilinearity & Leibniz Identities -/

lemma poissonBracket_add_left {R σ : Type*} [CommRing R] [Fintype σ]
    (f₁ f₂ g : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (f₁ + f₂) g = poissonBracket f₁ g + poissonBracket f₂ g := by
  simp only [poissonBracket, map_add, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma poissonBracket_add_right {R σ : Type*} [CommRing R] [Fintype σ]
    (f g₁ g₂ : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket f (g₁ + g₂) = poissonBracket f g₁ + poissonBracket f g₂ := by
  simp only [poissonBracket, map_add, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma poissonBracket_smul_left {R σ : Type*} [CommRing R] [Fintype σ]
    (c : R) (f g : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (c • f) g = c • poissonBracket f g := by
  simp only [poissonBracket, MvPolynomial.smul_eq_C_mul, Derivation.leibniz, pderiv_C,
    smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma poissonBracket_smul_right {R σ : Type*} [CommRing R] [Fintype σ]
    (c : R) (f g : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket f (c • g) = c • poissonBracket f g := by
  simp only [poissonBracket, MvPolynomial.smul_eq_C_mul, Derivation.leibniz, pderiv_C,
    smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma poissonBracket_mul_left {R σ : Type*} [CommRing R] [Fintype σ]
    (f₁ f₂ g : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (f₁ * f₂) g = f₁ * poissonBracket f₂ g + poissonBracket f₁ g * f₂ := by
  simp only [poissonBracket, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma poissonBracket_mul_right {R σ : Type*} [CommRing R] [Fintype σ]
    (f g₁ g₂ : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket f (g₁ * g₂) = g₁ * poissonBracket f g₂ + poissonBracket f g₁ * g₂ := by
  simp only [poissonBracket, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma poissonBracket_one_left {R σ : Type*} [CommRing R] [Fintype σ]
    (g : MvPolynomial (σ ⊕ σ) R) : poissonBracket (1 : MvPolynomial (σ ⊕ σ) R) g = 0 := by
  simp [poissonBracket]

lemma poissonBracket_one_right {R σ : Type*} [CommRing R] [Fintype σ]
    (f : MvPolynomial (σ ⊕ σ) R) : poissonBracket f (1 : MvPolynomial (σ ⊕ σ) R) = 0 := by
  simp [poissonBracket]

lemma poissonBracket_sum_left {R σ ι : Type*} [CommRing R] [Fintype σ]
    (s : Finset ι) (f : ι → MvPolynomial (σ ⊕ σ) R) (g : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (∑ i ∈ s, f i) g = ∑ i ∈ s, poissonBracket (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poissonBracket]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, poissonBracket_add_left, ih]

lemma poissonBracket_sum_right {R σ ι : Type*} [CommRing R] [Fintype σ]
    (s : Finset ι) (f : MvPolynomial (σ ⊕ σ) R) (g : ι → MvPolynomial (σ ⊕ σ) R) :
    poissonBracket f (∑ i ∈ s, g i) = ∑ i ∈ s, poissonBracket f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poissonBracket]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, poissonBracket_add_right, ih]

lemma poissonBracket_X_of_comm {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime] {n : ℕ}
    (v w : Fin n ⊕ Fin n) :
    ∃ U : WeylAlgebra S (Fin n),
      WeylAlgebra.of S v ^ p * WeylAlgebra.of S w ^ p -
        WeylAlgebra.of S w ^ p * WeylAlgebra.of S v ^ p = (p : S) • U ∧
      ∀ (F : Type*) [Field F] [CharP F p] (π : S →+* F),
        weylMap π U = - centerVal F p (poissonBracket (X v) (X w)) := by
  rcases v with i | i <;> rcases w with j | j
  · refine ⟨0, ?_, ?_⟩
    · have hc : Commute (xGen S i) (xGen S j) := WeylAlgebra.of_inl_mul_comm S i j
      rw [(hc.pow_left p |>.pow_right p).eq, sub_self, smul_zero]
    · intro F _ _ π; simp
  · by_cases hij : i = j
    · subst hij
      obtain ⟨U, hU1, hU2⟩ := weyl_comm_pow_p_self (S := S) p i
      refine ⟨U, hU1, fun F _ _ π => ?_⟩
      rw [hU2 F π, poissonBracket_X_inl_inr, if_pos rfl, map_one]
    · refine ⟨0, ?_, ?_⟩
      · have hc : Commute (xGen S i) (yGen S j) := WeylAlgebra.of_inl_mul_of_inr_of_ne S hij
        rw [(hc.pow_left p |>.pow_right p).eq, sub_self, smul_zero]
      · intro F _ _ π; simp [hij]
  · by_cases hij : i = j
    · subst hij
      obtain ⟨U, hU1, hU2⟩ := weyl_comm_pow_p_self (S := S) p i
      refine ⟨-U, ?_, fun F _ _ π => ?_⟩
      · rw [smul_neg, ← hU1, neg_sub]
      · rw [map_neg, hU2 F π, poissonBracket_X_inr_inl, if_pos rfl, map_neg, map_one]
    · refine ⟨0, ?_, ?_⟩
      · have hc : Commute (yGen S i) (xGen S j) :=
          (WeylAlgebra.of_inl_mul_of_inr_of_ne S (Ne.symm hij)).symm
        rw [(hc.pow_left p |>.pow_right p).eq, sub_self, smul_zero]
      · intro F _ _ π; simp [hij]
  · refine ⟨0, ?_, ?_⟩
    · have hc : Commute (yGen S i) (yGen S j) := WeylAlgebra.of_inr_mul_comm S i j
      rw [(hc.pow_left p |>.pow_right p).eq, sub_self, smul_zero]
    · intro F _ _ π; simp

/-- Commutator of two `p`-th-power PBW monomials in `WeylAlgebra S (Fin n)` is divisible by `p`,
and the quotient reduces mod `p` to `- {monomial ν 1, monomial τ 1}` inside the center. -/
lemma pbwMonomial_pow_p_comm.{u, v} {S : Type u} [CommRing S] (p : ℕ) [Fact p.Prime] {n : ℕ}
    (ν τ : (Fin n ⊕ Fin n) →₀ ℕ) :
    ∃ W : WeylAlgebra S (Fin n),
      pbwMonomial S (p • ν) * pbwMonomial S (p • τ) -
        pbwMonomial S (p • τ) * pbwMonomial S (p • ν) = (p : S) • W ∧
      ∀ (F : Type v) [Field F] [CharP F p] (π : S →+* F),
        weylMap π W = - centerVal F p (poissonBracket (monomial ν 1) (monomial τ 1)) := by
  let Good (a : WeylAlgebra S (Fin n)) (f : MvPolynomial (Fin n ⊕ Fin n) ℤ) : Prop :=
    ∀ (F : Type v) [Field F] [CharP F p] (π : S →+* F),
      weylMap π a = centerVal F p (MvPolynomial.map (Int.castRingHom F) f)
  let Pair (a b : WeylAlgebra S (Fin n)) (f g : MvPolynomial (Fin n ⊕ Fin n) ℤ) : Prop :=
    ∃ W : WeylAlgebra S (Fin n),
      a * b - b * a = (p : S) • W ∧
      ∀ (F : Type v) [Field F] [CharP F p] (π : S →+* F),
        weylMap π W = - centerVal F p
          (poissonBracket (MvPolynomial.map (Int.castRingHom F) f)
            (MvPolynomial.map (Int.castRingHom F) g))
  have hgood_one : Good 1 1 := fun F _ _ π => by simp
  have hgood_mul : ∀ {a₁ a₂ f₁ f₂}, Good a₁ f₁ → Good a₂ f₂ → Good (a₁ * a₂) (f₁ * f₂) := by
    intro a₁ a₂ f₁ f₂ h₁ h₂ F _ _ π
    rw [map_mul, h₁ F π, h₂ F π, map_mul (MvPolynomial.map (Int.castRingHom F)), map_mul]
  have hgood_pow : ∀ {a f}, Good a f → ∀ k : ℕ, Good (a ^ k) (f ^ k) := by
    intro a f ha k
    induction k with
    | zero => simpa using hgood_one
    | succ k ih => rw [pow_succ, pow_succ]; exact hgood_mul ih ha
  have hgood_gen : ∀ v : Fin n ⊕ Fin n, Good (WeylAlgebra.of S v ^ p) (X v) := fun v F _ _ π => by
    rw [map_pow, weylMap_of, map_X, centerVal_X]
  have hpair_one_left : ∀ b g, Pair 1 b 1 g := fun b g =>
    ⟨0, by simp, fun F _ _ π => by simp [poissonBracket_one_left]⟩
  have hpair_one_right : ∀ a f, Pair a 1 f 1 := fun a f =>
    ⟨0, by simp, fun F _ _ π => by simp [poissonBracket_one_right]⟩
  have hpair_mul_left : ∀ {a₁ a₂ b f₁ f₂ g},
      Good a₁ f₁ → Good a₂ f₂ → Pair a₁ b f₁ g → Pair a₂ b f₂ g → Pair (a₁ * a₂) b (f₁ * f₂) g := by
    rintro a₁ a₂ b f₁ f₂ g h₁ h₂ ⟨W₁, hW₁, hr₁⟩ ⟨W₂, hW₂, hr₂⟩
    refine ⟨a₁ * W₂ + W₁ * a₂, ?_, ?_⟩
    · have hid : a₁ * a₂ * b - b * (a₁ * a₂) = a₁ * (a₂ * b - b * a₂) + (a₁ * b - b * a₁) * a₂ := by
        noncomm_ring
      rw [hid, hW₁, hW₂, mul_smul_comm, smul_mul_assoc, ← smul_add]
    · intro F _ _ π
      rw [map_add, map_mul, map_mul, h₁ F π, h₂ F π, hr₁ F π, hr₂ F π,
        map_mul (MvPolynomial.map (Int.castRingHom F)), poissonBracket_mul_left,
        map_add, map_mul, map_mul]
      noncomm_ring
  have hpair_mul_right : ∀ {a b₁ b₂ f g₁ g₂},
      Good b₁ g₁ → Good b₂ g₂ → Pair a b₁ f g₁ → Pair a b₂ f g₂ → Pair a (b₁ * b₂) f (g₁ * g₂) := by
    rintro a b₁ b₂ f g₁ g₂ h₁ h₂ ⟨W₁, hW₁, hr₁⟩ ⟨W₂, hW₂, hr₂⟩
    refine ⟨b₁ * W₂ + W₁ * b₂, ?_, ?_⟩
    · have hid : a * (b₁ * b₂) - b₁ * b₂ * a = b₁ * (a * b₂ - b₂ * a) + (a * b₁ - b₁ * a) * b₂ := by
        noncomm_ring
      rw [hid, hW₁, hW₂, mul_smul_comm, smul_mul_assoc, ← smul_add]
    · intro F _ _ π
      rw [map_add, map_mul, map_mul, h₁ F π, h₂ F π, hr₁ F π, hr₂ F π,
        map_mul (MvPolynomial.map (Int.castRingHom F)), poissonBracket_mul_right,
        map_add, map_mul, map_mul]
      noncomm_ring
  have hpair_pow_left : ∀ {a b f g}, Good a f → Pair a b f g → ∀ k : ℕ, Pair (a ^ k) b (f ^ k) g := by
    intro a b f g ha hab k
    induction k with
    | zero => simpa using hpair_one_left b g
    | succ k ih => rw [pow_succ, pow_succ]; exact hpair_mul_left (hgood_pow ha k) ha ih hab
  have hpair_pow_right : ∀ {a b f g}, Good b g → Pair a b f g → ∀ k : ℕ, Pair a (b ^ k) f (g ^ k) := by
    intro a b f g hb hab k
    induction k with
    | zero => simpa using hpair_one_right a f
    | succ k ih => rw [pow_succ, pow_succ]; exact hpair_mul_right (hgood_pow hb k) hb ih hab
  have hpair_gen : ∀ v w : Fin n ⊕ Fin n, Pair (WeylAlgebra.of S v ^ p) (WeylAlgebra.of S w ^ p) (X v) (X w) := by
    intro v w
    obtain ⟨U, hU1, hU2⟩ := poissonBracket_X_of_comm (S := S) p v w
    refine ⟨U, hU1, fun F _ _ π => ?_⟩
    rw [hU2 F π, map_X, map_X]
  -- Lift from generators to `listMonoProd` on both sides.
  have hgood_list : ∀ (l : List (Fin n)) (ι : Fin n → Fin n ⊕ Fin n) (e : Fin n → ℕ),
      Good (listMonoProd l (fun i => WeylAlgebra.of S (ι i) ^ p) e)
        (listMonoProd l (fun i => (X (ι i) : MvPolynomial (Fin n ⊕ Fin n) ℤ)) e) := by
    intro l ι e
    induction l with
    | nil => exact hgood_one
    | cons i t ih =>
      rw [listMonoProd_cons, listMonoProd_cons]
      exact hgood_mul (hgood_pow (hgood_gen (ι i)) (e i)) ih
  have hpair_gen_list : ∀ (v : Fin n ⊕ Fin n) (l : List (Fin n)) (ι : Fin n → Fin n ⊕ Fin n) (e : Fin n → ℕ),
      Pair (WeylAlgebra.of S v ^ p)
        (listMonoProd l (fun i => WeylAlgebra.of S (ι i) ^ p) e)
        (X v)
        (listMonoProd l (fun i => (X (ι i) : MvPolynomial (Fin n ⊕ Fin n) ℤ)) e) := by
    intro v l ι e
    induction l with
    | nil => exact hpair_one_right _ _
    | cons i t ih =>
      rw [listMonoProd_cons, listMonoProd_cons]
      exact hpair_mul_right (hgood_pow (hgood_gen (ι i)) (e i)) (hgood_list t ι e)
        (hpair_pow_right (hgood_gen (ι i)) (hpair_gen v (ι i)) (e i)) ih
  have hpair_list_list : ∀ (l₁ l₂ : List (Fin n)) (ι₁ ι₂ : Fin n → Fin n ⊕ Fin n) (e₁ e₂ : Fin n → ℕ),
      Pair (listMonoProd l₁ (fun i => WeylAlgebra.of S (ι₁ i) ^ p) e₁)
        (listMonoProd l₂ (fun i => WeylAlgebra.of S (ι₂ i) ^ p) e₂)
        (listMonoProd l₁ (fun i => (X (ι₁ i) : MvPolynomial (Fin n ⊕ Fin n) ℤ)) e₁)
        (listMonoProd l₂ (fun i => (X (ι₂ i) : MvPolynomial (Fin n ⊕ Fin n) ℤ)) e₂) := by
    intro l₁ l₂ ι₁ ι₂ e₁ e₂
    induction l₁ with
    | nil => exact hpair_one_left _ _
    | cons i t ih =>
      rw [listMonoProd_cons, listMonoProd_cons]
      exact hpair_mul_left (hgood_pow (hgood_gen (ι₁ i)) (e₁ i)) (hgood_list t ι₁ e₁)
        (hpair_pow_left (hgood_gen (ι₁ i)) (hpair_gen_list (ι₁ i) l₂ ι₂ e₂) (e₁ i)) ih
  -- Assemble `pbwMonomial S (p • ν)` and `pbwMonomial S (p • τ)`.
  have hpbw_eq : ∀ μ : (Fin n ⊕ Fin n) →₀ ℕ,
      pbwMonomial S (p • μ) =
        listMonoProd (List.finRange n) (fun i => WeylAlgebra.of S (Sum.inr i) ^ p) (fun i => μ (Sum.inr i)) *
        listMonoProd (List.finRange n) (fun i => WeylAlgebra.of S (Sum.inl i) ^ p) (fun i => μ (Sum.inl i)) := by
    intro μ
    unfold pbwMonomial
    rw [show (fun i => (p • μ) (Sum.inr i)) = (fun i => p * μ (Sum.inr i)) from rfl,
      show (fun i => (p • μ) (Sum.inl i)) = (fun i => p * μ (Sum.inl i)) from rfl,
      monoProd_mul_exp, monoProd_mul_exp]
    rfl
  have hmon_eq : ∀ μ : (Fin n ⊕ Fin n) →₀ ℕ,
      (monomial μ 1 : MvPolynomial (Fin n ⊕ Fin n) ℤ) =
        listMonoProd (List.finRange n) (fun i => (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) ℤ)) (fun i => μ (Sum.inr i)) *
        listMonoProd (List.finRange n) (fun i => (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℤ)) (fun i => μ (Sum.inl i)) := by
    intro μ
    exact (monoProd_X_eq_monomial ℤ μ).symm
  have hP :=
    hpair_mul_left
      (hgood_list (List.finRange n) Sum.inr (fun i => ν (Sum.inr i)))
      (hgood_list (List.finRange n) Sum.inl (fun i => ν (Sum.inl i)))
      (hpair_mul_right
        (hgood_list (List.finRange n) Sum.inr (fun i => τ (Sum.inr i)))
        (hgood_list (List.finRange n) Sum.inl (fun i => τ (Sum.inl i)))
        (hpair_list_list _ _ Sum.inr Sum.inr _ _)
        (hpair_list_list _ _ Sum.inr Sum.inl _ _))
      (hpair_mul_right
        (hgood_list (List.finRange n) Sum.inr (fun i => τ (Sum.inr i)))
        (hgood_list (List.finRange n) Sum.inl (fun i => τ (Sum.inl i)))
        (hpair_list_list _ _ Sum.inl Sum.inr _ _)
        (hpair_list_list _ _ Sum.inl Sum.inl _ _))
  rw [← hpbw_eq ν, ← hpbw_eq τ, ← hmon_eq ν, ← hmon_eq τ] at hP
  obtain ⟨W, hW1, hW2⟩ := hP
  refine ⟨W, hW1, fun F _ _ π => ?_⟩
  have h := hW2 F π
  simpa [map_monomial] using h

/-- Mod-`p` Poisson transfer theorem: if `φS` is an endomorphism of `WeylAlgebra S (Fin n)` where
`p` is a non-zero-divisor in `S` and the joint kernel of a family of characteristic-`p` field
reductions `π j : S →+* F j` is `p * S`, then for every `j₀`, `centerEnd (weylBaseChange (π j₀) φS)`
is a Poisson endomorphism. -/
theorem centerEnd_isPoisson_of_lift {S : Type*} [CommRing S] {n : ℕ}
    (p : ℕ) [Fact p.Prime]
    (hp_nzd : ∀ s : S, (p : S) * s = 0 → s = 0)
    (φS : WeylAlgebra S (Fin n) →ₐ[S] WeylAlgebra S (Fin n))
    {ι : Type*} (F : ι → Type*) [∀ j, Field (F j)] [∀ j, CharP (F j) p]
    (π : ∀ j, S →+* F j)
    (hker : ∀ s : S, (∀ j, π j s = 0) → ∃ t : S, s = (p : S) * t)
    (j₀ : ι) :
    Arxiv.«math.0608009».IsPoissonEndomorphism (centerEnd (weylBaseChange (π j₀) φS)) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_weyl_nzd : ∀ a : WeylAlgebra S (Fin n), (p : S) • a = 0 → a = 0 := by
    intro a ha
    apply (pbwEquiv S).injective
    ext μ
    have hcoeff := congrArg (fun x => coeff μ (pbwEquiv S x)) ha
    rw [map_smul, coeff_smul, smul_eq_mul, map_zero, coeff_zero] at hcoeff
    rw [map_zero, coeff_zero]
    exact hp_nzd _ hcoeff
  -- Split `φS (of S v ^ p) = P v + (p : S) • E v`, where `P v` uses only `p`-divisible PBW monomials.
  have hsplit : ∀ v : Fin n ⊕ Fin n,
      ∃ (Q : MvPolynomial (Fin n ⊕ Fin n) S) (E : WeylAlgebra S (Fin n)),
        φS (WeylAlgebra.of S v ^ p) =
          (∑ ν ∈ Q.support, coeff ν Q • pbwMonomial S (p • ν)) + (p : S) • E ∧
        MvPolynomial.map (π j₀) Q = centerEnd (weylBaseChange (π j₀) φS) (X v) := by
    intro v
    set A := φS (WeylAlgebra.of S v ^ p)
    set f := pbwEquiv S A
    let Sdiv := f.support.filter (fun μ => ∀ u, p ∣ μ u)
    let Snon := f.support.filter (fun μ => ¬ ∀ u, p ∣ μ u)
    have hnon_dvd : ∀ μ ∈ Snon, ∃ t : S, coeff μ f = (p : S) * t := by
      intro μ hμ
      apply hker
      intro j
      have hAj : weylMap (π j) A ∈ Subalgebra.center (F j) (WeylAlgebra (F j) (Fin n)) := by
        rw [show A = φS (WeylAlgebra.of S v ^ p) from rfl, weylMap_end, map_pow, weylMap_of]
        exact weyl_end_preserves_center _ _ (of_pow_p_mem_center (F j) p v)
      obtain ⟨g, hg⟩ := centerEmb_surjective (F j) p ⟨weylMap (π j) A, hAj⟩
      have hEq : weylMap (π j) A = centerVal (F j) p g := (congrArg Subtype.val hg).symm
      have hc := congrArg (fun x => coeff μ (pbwEquiv (F j) x)) hEq
      rw [pbwEquiv_weylMap, coeff_map, pbwEquiv_centerVal_coeff,
        if_neg (Finset.mem_filter.mp hμ).2] at hc
      exact hc
    let E_fun : ((Fin n ⊕ Fin n) →₀ ℕ) → S := fun μ =>
      if h : μ ∈ Snon then Classical.choose (hnon_dvd μ h) else 0
    have hE_spec : ∀ μ ∈ Snon, coeff μ f = (p : S) * E_fun μ := fun μ hμ => by
      simp only [E_fun, dif_pos hμ]
      exact Classical.choose_spec (hnon_dvd μ hμ)
    let E : WeylAlgebra S (Fin n) := ∑ μ ∈ Snon, E_fun μ • pbwMonomial S μ
    let Q : MvPolynomial (Fin n ⊕ Fin n) S :=
      ∑ μ ∈ Sdiv, monomial (finsuppDiv p μ) (coeff μ f)
    have hA_eq : A = (∑ μ ∈ Sdiv, coeff μ f • pbwMonomial S μ) + (p : S) • E := by
      have hf_sum : A = ∑ μ ∈ f.support, coeff μ f • pbwMonomial S μ := by
        have h1 := (pbwEquiv S).symm_apply_apply A
        rw [← h1]
        change (pbwEquiv S).symm f = _
        conv_lhs => rw [f.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => pbwEquiv_symm_monomial S μ (coeff μ f)
      rw [hf_sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun μ => ∀ u, p ∣ μ u)]
      congr 1
      simp only [E, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun μ hμ => by rw [hE_spec μ hμ]
    have hQ_sum : ∑ ν ∈ Q.support, coeff ν Q • pbwMonomial S (p • ν) =
        ∑ μ ∈ Sdiv, coeff μ f • pbwMonomial S μ := by
      have hinj : Set.InjOn (finsuppDiv p) (Sdiv : Set ((Fin n ⊕ Fin n) →₀ ℕ)) := by
        intro μ₁ hμ₁ μ₂ hμ₂ hEq
        have hd₁ := (Finset.mem_filter.mp hμ₁).2
        have hd₂ := (Finset.mem_filter.mp hμ₂).2
        ext u
        have hu := congrArg (fun m => m u) hEq
        simp only [finsuppDiv, Finsupp.mapRange_apply] at hu
        rw [← Nat.mul_div_cancel' (hd₁ u), ← Nat.mul_div_cancel' (hd₂ u), hu]
      have hQ_supp : Q.support = Sdiv.image (finsuppDiv p) := by
        ext ν
        simp only [Q, mem_support_iff, coeff_sum, Finset.mem_image]
        constructor
        · intro hne
          obtain ⟨μ, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [coeff_monomial] at hterm
          split_ifs at hterm with hEq
          · exact ⟨μ, hμ, hEq⟩
          · exact absurd rfl hterm
        · rintro ⟨μ, hμ, rfl⟩
          rw [Finset.sum_eq_single μ]
          · rw [coeff_monomial, if_pos rfl]
            exact mem_support_iff.mp (Finset.mem_filter.mp hμ).1
          · intro τ hτ hτμ
            rw [coeff_monomial, if_neg (fun hEq => hτμ (hinj hτ hμ hEq))]
          · intro hnot; exact absurd hμ hnot
      rw [hQ_supp, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hcoeffQ : coeff (finsuppDiv p μ) Q = coeff μ f := by
        simp only [Q, coeff_sum]
        rw [Finset.sum_eq_single μ]
        · rw [coeff_monomial, if_pos rfl]
        · intro τ hτ hτμ; rw [coeff_monomial, if_neg (fun hEq => hτμ (hinj hτ hμ hEq))]
        · intro hnot; exact absurd hμ hnot
      have hpmul : p • finsuppDiv p μ = μ := by
        ext u
        simp only [Finsupp.smul_apply, smul_eq_mul, finsuppDiv, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' ((Finset.mem_filter.mp hμ).2 u)
      rw [hcoeffQ, hpmul]
    refine ⟨Q, E, hQ_sum.symm ▸ hA_eq, ?_⟩
    apply centerVal_injective (F j₀) p
    rw [centerVal_centerEnd, centerVal_X]
    have hmapA := congrArg (weylMap (π j₀)) (hQ_sum.symm ▸ hA_eq)
    rw [show A = φS (WeylAlgebra.of S v ^ p) from rfl, weylMap_end, map_pow, weylMap_of,
      map_add, weylMap_smul, map_natCast, CharP.cast_eq_zero (F j₀) p, zero_smul, add_zero,
      map_sum] at hmapA
    rw [hmapA]
    conv_lhs => rw [Q.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_monomial, centerVal_monomial, weylMap_smul, weylMap_pbwMonomial]
  choose Q E hsplit_eq hQ_map using hsplit
  intro v w
  let ψ := centerEnd (weylBaseChange (π j₀) φS)
  -- Compute `[φS (of S v ^ p), φS (of S w ^ p)]` via LHS = `φS ([(of S v)^p, (of S w)^p])`.
  obtain ⟨U, hU1, hU2⟩ := poissonBracket_X_of_comm (S := S) p v w
  have hLHS : φS (WeylAlgebra.of S v ^ p) * φS (WeylAlgebra.of S w ^ p) -
      φS (WeylAlgebra.of S w ^ p) * φS (WeylAlgebra.of S v ^ p) = (p : S) • φS U := by
    rw [← map_mul, ← map_mul, ← map_sub, hU1, map_smul]
  -- Compute RHS via `hsplit_eq v` and `hsplit_eq w`.
  let Pv := ∑ ν ∈ (Q v).support, coeff ν (Q v) • pbwMonomial S (p • ν)
  let Pw := ∑ τ ∈ (Q w).support, coeff τ (Q w) • pbwMonomial S (p • τ)
  choose Wmon hWmon1 hWmon2 using pbwMonomial_pow_p_comm (S := S) p
  let W_PQ : WeylAlgebra S (Fin n) :=
    ∑ ν ∈ (Q v).support, ∑ τ ∈ (Q w).support, (coeff ν (Q v) * coeff τ (Q w)) • Wmon ν τ
  have hPQ_comm : Pv * Pw - Pw * Pv = (p : S) • W_PQ := by
    have hmul : ∀ (A B : MvPolynomial (Fin n ⊕ Fin n) S),
        (∑ ν ∈ A.support, coeff ν A • pbwMonomial S (p • ν)) *
          (∑ τ ∈ B.support, coeff τ B • pbwMonomial S (p • τ)) =
        ∑ ν ∈ A.support, ∑ τ ∈ B.support,
          (coeff ν A * coeff τ B) • (pbwMonomial S (p • ν) * pbwMonomial S (p • τ)) := by
      intro A B
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h1 : Pv * Pw - Pw * Pv =
        ∑ ν ∈ (Q v).support, ∑ τ ∈ (Q w).support,
          (coeff ν (Q v) * coeff τ (Q w)) •
            (pbwMonomial S (p • ν) * pbwMonomial S (p • τ) -
             pbwMonomial S (p • τ) * pbwMonomial S (p • ν)) := by
      dsimp only [Pv, Pw]
      rw [hmul (Q v) (Q w), hmul (Q w) (Q v)]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => by
        rw [mul_comm (coeff τ (Q w)) (coeff ν (Q v)), ← smul_sub]
    rw [h1]
    simp only [W_PQ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => by
      rw [hWmon1 ν τ, smul_smul, mul_comm (p : S)]
  have hRHS : φS (WeylAlgebra.of S v ^ p) * φS (WeylAlgebra.of S w ^ p) -
      φS (WeylAlgebra.of S w ^ p) * φS (WeylAlgebra.of S v ^ p) =
      (p : S) • (W_PQ + (Pv * E w - E w * Pv) + (E v * Pw - Pw * E v) +
        (p : S) • (E v * E w - E w * E v)) := by
    rw [hsplit_eq v, hsplit_eq w]
    change (Pv + (p : S) • E v) * (Pw + (p : S) • E w) -
      (Pw + (p : S) • E w) * (Pv + (p : S) • E v) = _
    have hid : (Pv + (p : S) • E v) * (Pw + (p : S) • E w) -
        (Pw + (p : S) • E w) * (Pv + (p : S) • E v) =
        (Pv * Pw - Pw * Pv) + (p : S) • (Pv * E w - E w * Pv) +
        (p : S) • (E v * Pw - Pw * E v) + (p : S) • ((p : S) • (E v * E w - E w * E v)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
      abel
    rw [hid, hPQ_comm, smul_add, smul_add, smul_add]
  have heq_p : (p : S) • (φS U - (W_PQ + (Pv * E w - E w * Pv) + (E v * Pw - Pw * E v) +
      (p : S) • (E v * E w - E w * E v))) = 0 := by
    rw [smul_sub, ← hLHS, ← hRHS, sub_self]
  have heq_S : φS U = W_PQ + (Pv * E w - E w * Pv) + (E v * Pw - Pw * E v) +
      (p : S) • (E v * E w - E w * E v) := sub_eq_zero.mp (hp_weyl_nzd _ heq_p)
  -- Apply `weylMap (π j₀)` to `heq_S`.
  have hmap_eq := congrArg (weylMap (π j₀)) heq_S
  have hPv_map : weylMap (π j₀) Pv = centerVal (F j₀) p (ψ (X v)) := by
    rw [← hQ_map v]
    conv_rhs => rw [(Q v).as_sum, map_sum, map_sum]
    simp only [Pv, map_sum]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [weylMap_smul, weylMap_pbwMonomial, map_monomial, centerVal_monomial]
  have hPw_map : weylMap (π j₀) Pw = centerVal (F j₀) p (ψ (X w)) := by
    rw [← hQ_map w]
    conv_rhs => rw [(Q w).as_sum, map_sum, map_sum]
    simp only [Pw, map_sum]
    refine Finset.sum_congr rfl fun τ _ => by
      rw [weylMap_smul, weylMap_pbwMonomial, map_monomial, centerVal_monomial]
  have hLHS_map : weylMap (π j₀) (φS U) = - centerVal (F j₀) p (poissonBracket (X v) (X w)) := by
    rw [weylMap_end, hU2 (F j₀) (π j₀), map_neg]
    congr 1
    -- `poissonBracket (X v) (X w)` is a scalar multiple of `1`, hence fixed by `weylBaseChange (π j₀) φS`.
    rcases v with i | i <;> rcases w with j | j
    · simp
    · simp only [poissonBracket_X_inl_inr]
      split_ifs <;> simp
    · simp only [poissonBracket_X_inr_inl]
      split_ifs <;> simp
    · simp
  have hW_map : weylMap (π j₀) W_PQ = - centerVal (F j₀) p (poissonBracket (ψ (X v)) (ψ (X w))) := by
    simp only [W_PQ, map_sum, weylMap_smul, map_mul]
    have h1 : ∑ ν ∈ (Q v).support, ∑ τ ∈ (Q w).support,
        (π j₀ (coeff ν (Q v)) * π j₀ (coeff τ (Q w))) • weylMap (π j₀) (Wmon ν τ) =
        - centerVal (F j₀) p (∑ ν ∈ (Q v).support, ∑ τ ∈ (Q w).support,
          (π j₀ (coeff ν (Q v)) * π j₀ (coeff τ (Q w))) •
            poissonBracket (monomial ν 1) (monomial τ 1)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hWmon2 ν τ (F j₀) (π j₀), map_smul, smul_neg]
    rw [h1]
    congr 2
    rw [← hQ_map v, ← hQ_map w]
    conv_rhs => rw [(Q v).as_sum, (Q w).as_sum, map_sum, map_sum,
      poissonBracket_sum_left]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [poissonBracket_sum_right]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_monomial, map_monomial,
      show monomial ν (π j₀ (coeff ν (Q v))) = π j₀ (coeff ν (Q v)) • monomial ν 1 by
        rw [smul_monomial, smul_eq_mul, mul_one],
      show monomial τ (π j₀ (coeff τ (Q w))) = π j₀ (coeff τ (Q w)) • monomial τ 1 by
        rw [smul_monomial, smul_eq_mul, mul_one],
      poissonBracket_smul_left, poissonBracket_smul_right, smul_smul]
  have hcomm1 : weylMap (π j₀) (Pv * E w - E w * Pv) = 0 := by
    rw [map_sub, map_mul, map_mul, hPv_map,
      Subalgebra.mem_center_iff.mp (centerVal_mem_center (F j₀) p (ψ (X v))) _, sub_self]
  have hcomm2 : weylMap (π j₀) (E v * Pw - Pw * E v) = 0 := by
    rw [map_sub, map_mul, map_mul, hPw_map,
      Subalgebra.mem_center_iff.mp (centerVal_mem_center (F j₀) p (ψ (X w))) _, sub_self]
  have hp0 : weylMap (π j₀) ((p : S) • (E v * E w - E w * E v)) = 0 := by
    rw [weylMap_smul, map_natCast, CharP.cast_eq_zero (F j₀) p, zero_smul]
  rw [hLHS_map, map_add, map_add, map_add, hW_map, hcomm1, hcomm2, hp0,
    add_zero, add_zero, add_zero] at hmap_eq
  exact (centerVal_injective (F j₀) p (neg_inj.mp hmap_eq)).symm

/- ### Good Specialization Theorem for Finitely Generated ℤ-Subalgebras of Characteristic-Zero Fields -/

lemma squarefree_prime_factors_dvd {K : Type*} [Field K] {f h : Polynomial K}
    (hsq : Squarefree f) (M : Multiset (Polynomial K))
    (hprime : ∀ g ∈ M, Prime g) (hass : Associated M.prod f)
    (hdvd : ∀ g ∈ M, g ∣ h) : f ∣ h := by
  have hsqM : Squarefree M.prod := by
    obtain ⟨u, hu⟩ := hass
    intro x hx
    have hx' : x * x ∣ f := dvd_trans hx ⟨u, hu.symm⟩
    exact hsq x hx'
  have hM_dvd : ∀ (s : Multiset (Polynomial K)),
      Squarefree s.prod → (∀ g ∈ s, Prime g) → (∀ g ∈ s, g ∣ h) → s.prod ∣ h := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _ _ _; simp
    | cons a t ih =>
      intro hsq_at hpr_at hdvd_at
      rw [Multiset.prod_cons] at hsq_at ⊢
      have ha_pr : Prime a := hpr_at a (Multiset.mem_cons_self a t)
      have ht_pr : ∀ g ∈ t, Prime g := fun g hg => hpr_at g (Multiset.mem_cons_of_mem hg)
      have ha_dvd : a ∣ h := hdvd_at a (Multiset.mem_cons_self a t)
      have ht_sq : Squarefree t.prod := fun x hx => hsq_at x (dvd_mul_of_dvd_right hx a)
      have ht_dvd : t.prod ∣ h := ih ht_sq ht_pr (fun g hg => hdvd_at g (Multiset.mem_cons_of_mem hg))
      have hnot : ¬ a ∣ t.prod := by
        intro hdiv
        have hsqa : a * a ∣ a * t.prod := mul_dvd_mul_left a hdiv
        exact ha_pr.not_isUnit (hsq_at a hsqa)
      have hcop : IsCoprime a t.prod := ha_pr.irreducible.coprime_iff_not_dvd.mpr hnot
      exact hcop.mul_dvd ha_dvd ht_dvd
  exact hass.dvd_iff_dvd_left.mp (hM_dvd M hsqM hprime hdvd)

/-- Helper: If `T ⊆ S₀` is `ℚ`-algebraically independent while `insert s T` is `ℚ`-algebraically
dependent, then `s` is integral over `ℚ(T)`. -/
lemma isIntegral_of_dep_insert {L : Type} [Field L] [CharZero L] [DecidableEq L]
    {S₀ T : Finset L} (hT_sub : T ⊆ S₀)
    (hT_indep : Function.Injective (MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L)))
    {s : L} (hs : s ∈ (S₀ : Set L)) (hsT : s ∉ T)
    (hnot_indep : ¬ Function.Injective
      (MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : ↥(insert s T) → L))) :
    let KT : IntermediateField ℚ L := IntermediateField.adjoin ℚ (T : Set L)
    let K₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S₀ : Set L)
    let _ : Algebra KT K₀ := RingHom.toAlgebra
      (IntermediateField.inclusion (IntermediateField.adjoin.mono ℚ _ _ (by exact_mod_cast hT_sub)))
    IsIntegral KT (⟨s, IntermediateField.subset_adjoin ℚ _ hs⟩ : K₀) := by
  classical
  intro KT K₀ _
  have hex_ker : ∃ P : MvPolynomial ↥(insert s T) ℚ, P ≠ 0 ∧
      MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : ↥(insert s T) → L) P = 0 := by
    by_contra hall; push Not at hall
    apply hnot_indep
    intro p₁ p₂ h
    apply sub_eq_zero.mp
    by_contra hne
    exact hall (p₁ - p₂) hne (by rw [map_sub, h, sub_self])
  obtain ⟨P, hP0, hPeval⟩ := hex_ker
  let vs : ↥(insert s T) := ⟨s, Finset.mem_insert_self s T⟩
  let g_var : ↥(insert s T) → Polynomial KT := fun u =>
    if h : u.1 = s then Polynomial.X
    else Polynomial.C ⟨u.1, IntermediateField.subset_adjoin ℚ _
      ((Finset.mem_insert.mp u.2).resolve_left h)⟩
  let q : Polynomial KT := MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ KT)) g_var P
  have hq_ne : q ≠ 0 := by
    have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
    obtain ⟨μmax, hμmax, _⟩ := Finset.exists_max_image P.support (fun μ => μ vs) hne
    set m := μmax vs
    let h_m : MvPolynomial T ℚ :=
      ∑ μ ∈ P.support.filter (fun μ => μ vs = m),
        monomial (Finsupp.equivFunOnFinite.symm (fun t : T =>
          μ ⟨t.1, Finset.mem_insert_of_mem t.2⟩)) (coeff μ P)
    have h_m_ne : h_m ≠ 0 := by
      intro h0
      let ν₀ : T →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun t : T => μmax ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
      have hc0 := congrArg (coeff ν₀) h0
      rw [coeff_zero, coeff_sum] at hc0
      rw [Finset.sum_eq_single μmax] at hc0
      · rw [coeff_monomial, if_pos rfl] at hc0
        exact mem_support_iff.mp hμmax hc0
      · intro μ hμ hne'
        rw [Finset.mem_filter] at hμ
        rw [coeff_monomial, if_neg]
        intro hEq
        apply hne'
        ext u
        by_cases hus : u = vs
        · subst hus; exact hμ.2
        · have huT : u.1 ∈ T := (Finset.mem_insert.mp u.2).resolve_left
            (fun h => hus (Subtype.ext h))
          exact congrArg (fun τ => τ ⟨u.1, huT⟩) hEq
      · intro hnot
        have hmem_f : μmax ∈ P.support.filter (fun μ => μ vs = m) :=
          Finset.mem_filter.mpr ⟨hμmax, rfl⟩
        exact absurd hmem_f hnot
    have hq_coeff : (q.coeff m : L) =
        MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L) h_m := by
      change ((MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ KT)) g_var P).coeff m : L) = _
      conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
      simp only [h_m, map_sum, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      have hprod : μ.prod (fun u k => g_var u ^ k) =
          Polynomial.C (∏ t : T, (⟨t.1, IntermediateField.subset_adjoin ℚ _ t.2⟩ : KT) ^
            μ ⟨t.1, Finset.mem_insert_of_mem t.2⟩) * Polynomial.X ^ (μ vs) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vs), mul_comm]
        have hvs : g_var vs = Polynomial.X := by simp [g_var, vs]
        rw [hvs, map_prod]
        congr 1
        refine Finset.prod_bij (fun u hu => (⟨u.1, (Finset.mem_insert.mp u.2).resolve_left
            (fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h))⟩ : T))
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (Subtype.val : T → L) h))
          (fun t _ => ⟨⟨t.1, Finset.mem_insert_of_mem t.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hsT (by
              have h' : t.1 = s := congrArg Subtype.val h
              exact h' ▸ t.2), Finset.mem_univ _⟩,
            Subtype.ext rfl⟩)
          (fun u hu => by
            have hne_s : u.1 ≠ s := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            simp only [g_var, dif_neg hne_s, ← map_pow])
      rw [hprod, ← mul_assoc, RingHom.comp_apply, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hμm : μ vs = m
      · rw [if_pos hμm.symm, if_pos hμm, aeval_monomial]
        simp only [IntermediateField.coe_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), SubmonoidClass.coe_finsetProd,
          SubmonoidClass.coe_pow]
        rfl
      · rw [if_neg (Ne.symm hμm), if_neg hμm, ZeroMemClass.coe_zero]
    intro hq0
    rw [hq0, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hq_coeff
    exact h_m_ne (hT_indep (by simpa using hq_coeff.symm))
  have hq_eval : Polynomial.aeval (⟨s, IntermediateField.subset_adjoin ℚ _ hs⟩ : K₀) q = 0 := by
    apply Subtype.ext
    have hval : ∀ g : MvPolynomial ↥(insert s T) ℚ,
        ((Polynomial.aeval (⟨s, IntermediateField.subset_adjoin ℚ _ hs⟩ : K₀)
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ KT)) g_var g) : K₀) : L) =
        MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : ↥(insert s T) → L) g := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | monomial μ a =>
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, RingHom.comp_apply,
          map_mul, Polynomial.aeval_C, aeval_monomial]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          map_prod, IntermediateField.coe_mul, SubmonoidClass.coe_finsetProd]
        congr 1
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [map_pow, SubmonoidClass.coe_pow]
        by_cases hus : u.1 = s
        · simp [g_var, hus]
        · simp only [g_var, dif_neg hus, Polynomial.aeval_C]
          rfl
      | add g₁ g₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, IntermediateField.coe_add, h₁, h₂]
    exact (hval P).trans hPeval
  exact IsAlgebraic.isIntegral ⟨q, hq_ne, hq_eval⟩

/-- Helper 7B.1: Pick a maximal `ℚ`-algebraically independent subset `T ⊆ S₀`, show `ℚ(T)` is the
fraction field of `ℤ[T]`, and show `ℚ(S₀)` is finite-dimensional over `ℚ(T)`. -/
lemma exists_max_alg_indep {L : Type} [Field L] [CharZero L] (S₀ : Finset L) :
    ∃ (T : Finset L) (_ : T ⊆ S₀),
      Function.Injective (MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L)) ∧
      (∀ x : IntermediateField.adjoin ℚ (T : Set L),
        ∃ p q : MvPolynomial T ℤ, q ≠ 0 ∧
          (x : L) * MvPolynomial.aeval (R := ℤ) (S₁ := L) (Subtype.val : T → L) q =
            MvPolynomial.aeval (R := ℤ) (S₁ := L) (Subtype.val : T → L) p) ∧
      (∀ (hKT_le : IntermediateField.adjoin ℚ (T : Set L) ≤ IntermediateField.adjoin ℚ (S₀ : Set L)),
        let _ : Algebra (IntermediateField.adjoin ℚ (T : Set L)) (IntermediateField.adjoin ℚ (S₀ : Set L)) :=
          RingHom.toAlgebra (IntermediateField.inclusion hKT_le)
        FiniteDimensional (IntermediateField.adjoin ℚ (T : Set L))
          (IntermediateField.adjoin ℚ (S₀ : Set L))) := by
  classical
  let Indep (T : Finset L) : Prop :=
    Function.Injective (MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L))
  let Valid : Finset (Finset L) := S₀.powerset.filter Indep
  have hValid_ne : Valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S₀, ?_⟩⟩
    intro p₁ p₂ h
    ext μ
    have hμ0 : μ = 0 := Finsupp.ext fun x => (Finset.notMem_empty _ x.2).elim
    subst hμ0
    have hp1 : p₁ = C (coeff 0 p₁) := by
      ext τ; have hτ0 : τ = 0 := Finsupp.ext fun x => (Finset.notMem_empty _ x.2).elim; subst hτ0; simp
    have hp2 : p₂ = C (coeff 0 p₂) := by
      ext τ; have hτ0 : τ = 0 := Finsupp.ext fun x => (Finset.notMem_empty _ x.2).elim; subst hτ0; simp
    rw [hp1, hp2, aeval_C, aeval_C] at h
    exact (algebraMap ℚ L).injective h
  obtain ⟨T, hTV, hTmax⟩ := Finset.exists_max_image Valid Finset.card hValid_ne
  have hT_sub : T ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hTV).1
  have hT_indep : Indep T := (Finset.mem_filter.mp hTV).2
  let KT : IntermediateField ℚ L := IntermediateField.adjoin ℚ (T : Set L)
  let K₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S₀ : Set L)
  let evalZ : MvPolynomial T ℤ →+* L :=
    (MvPolynomial.aeval (R := ℤ) (S₁ := L) (Subtype.val : T → L)).toRingHom
  have hevalZ_inj : Function.Injective evalZ := by
    intro p₁ p₂ h
    have hcompat : ∀ g : MvPolynomial T ℤ,
        MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L)
          (MvPolynomial.map (Int.castRingHom ℚ) g) = evalZ g := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | monomial μ a => simp [evalZ, map_monomial, aeval_monomial]
      | add g₁ g₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have hq : MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L)
        (MvPolynomial.map (Int.castRingHom ℚ) p₁) =
        MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L)
        (MvPolynomial.map (Int.castRingHom ℚ) p₂) := by
      rw [hcompat, hcompat, h]
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hT_indep hq)
  have hKT_frac : ∀ x : KT, ∃ p q : MvPolynomial T ℤ, q ≠ 0 ∧ (x : L) * evalZ q = evalZ p := by
    let F_T : Subfield L :=
      { carrier := { x : L | ∃ p q : MvPolynomial T ℤ, q ≠ 0 ∧ x * evalZ q = evalZ p }
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul, add_mul, ← h₁, ← h₂]; ring
        neg_mem' := by
          rintro x ⟨p, q, hq, h⟩
          refine ⟨-p, q, hq, ?_⟩
          rw [map_neg, ← h, neg_mul]
        mul_mem' := by
          rintro x y ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
          refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          rw [map_mul, map_mul, ← h₁, ← h₂]; ring
        inv_mem' := by
          rintro x ⟨p, q, hq, h⟩
          by_cases hp0 : p = 0
          · subst hp0
            have hq0 : evalZ q ≠ 0 := fun h0 => hq (hevalZ_inj (by simpa using h0))
            have hx0 : x = 0 := (mul_eq_zero.mp (by simpa using h)).resolve_right hq0
            rw [hx0, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
          · refine ⟨q, p, hp0, ?_⟩
            have hp_eval : evalZ p ≠ 0 := fun h0 => hp0 (hevalZ_inj (by simpa using h0))
            have hx0 : x ≠ 0 := fun h0 => hp_eval (by rw [← h, h0, zero_mul])
            rw [← h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul] }
    have hFT_le : (KT : Set L) ⊆ (F_T : Set L) := by
      have h_if : KT ≤ IntermediateField.mk (K := ℚ) (L := L)
          { F_T.toSubring with
            algebraMap_mem' := fun r => by
              refine ⟨C r.num, C (r.den : ℤ), by simp [r.pos.ne'], ?_⟩
              simp only [evalZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
              have hcast := congrArg (algebraMap ℚ L) (Rat.mul_den_eq_num r)
              rw [map_mul, map_natCast, map_intCast] at hcast
              rw [eq_intCast, eq_intCast, Int.cast_natCast]
              exact hcast }
          (fun _ hx => F_T.inv_mem hx) := by
        rw [IntermediateField.adjoin_le_iff]
        intro t ht
        exact ⟨X ⟨t, ht⟩, 1, one_ne_zero, by simp [evalZ]⟩
      exact h_if
    intro x
    exact hFT_le x.2
  refine ⟨T, hT_sub, hT_indep, hKT_frac, ?_⟩
  intro hKT_le
  let _ : Algebra KT K₀ := RingHom.toAlgebra (IntermediateField.inclusion hKT_le)
  have hS₀_int : ∀ s (hs : s ∈ (S₀ : Set L)), IsIntegral KT (⟨s, IntermediateField.subset_adjoin ℚ _ hs⟩ : K₀) := by
    intro s hs
    by_cases hsT : s ∈ T
    · have hmem : (⟨s, IntermediateField.subset_adjoin ℚ _ hs⟩ : K₀) =
          algebraMap KT K₀ ⟨s, IntermediateField.subset_adjoin ℚ _ hsT⟩ := rfl
      rw [hmem]
      exact isIntegral_algebraMap
    · have hnot_indep : ¬ Indep (insert s T) := by
        intro hind
        have hins_sub : insert s T ⊆ S₀ := Finset.insert_subset hs hT_sub
        have hins_mem : insert s T ∈ Valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hind⟩
        have hle := hTmax (insert s T) hins_mem
        rw [Finset.card_insert_of_notMem hsT] at hle
        omega
      exact isIntegral_of_dep_insert hT_sub hT_indep hs hsT hnot_indep
  let S_K₀ : Set K₀ := (fun s : S₀ => (⟨s.1, IntermediateField.subset_adjoin ℚ _ s.2⟩ : K₀)) '' Set.univ
  have hK₀_eq : IntermediateField.adjoin KT S_K₀ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let F_sub_sf : Subfield L :=
      { carrier := { y : L | ∃ hy : y ∈ K₀, (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin KT S_K₀ }
        zero_mem' := ⟨K₀.zero_mem, Subfield.zero_mem _⟩
        one_mem' := ⟨K₀.one_mem, Subfield.one_mem _⟩
        add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨K₀.add_mem hx1 hy1, Subfield.add_mem _ hx2 hy2⟩
        neg_mem' := fun ⟨hx1, hx2⟩ => ⟨K₀.neg_mem hx1, Subfield.neg_mem _ hx2⟩
        mul_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => ⟨K₀.mul_mem hx1 hy1, Subfield.mul_mem _ hx2 hy2⟩
        inv_mem' := fun _ ⟨hx1, hx2⟩ => ⟨K₀.inv_mem hx1, Subfield.inv_mem _ hx2⟩ }
    let F_sub : IntermediateField ℚ L :=
      IntermediateField.mk
        { F_sub_sf.toSubring with
          algebraMap_mem' := fun r => ⟨K₀.algebraMap_mem r, by
            have : (⟨algebraMap ℚ L r, K₀.algebraMap_mem r⟩ : K₀) =
                algebraMap KT K₀ (algebraMap ℚ KT r) := rfl
            rw [this]; exact IntermediateField.algebraMap_mem _ _⟩ }
        (fun _ hx => F_sub_sf.inv_mem hx)
    have hle : K₀ ≤ F_sub := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      exact ⟨IntermediateField.subset_adjoin ℚ _ hs,
        IntermediateField.subset_adjoin KT S_K₀ ⟨⟨s, hs⟩, Set.mem_univ _, rfl⟩⟩
    exact (hle x.2).2
  have hfin_adjoin : FiniteDimensional KT (IntermediateField.adjoin KT S_K₀) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨⟨s, hs⟩, _, rfl⟩
      exact hS₀_int s hs)
  let e : (IntermediateField.adjoin KT S_K₀) ≃ₗ[KT] K₀ :=
    (IntermediateField.equivOfEq hK₀_eq).trans IntermediateField.topEquiv |>.toLinearEquiv
  exact Module.Finite.equiv e

/-- Helper 7B.2: Lift `R = ℤ[S₀]` into `AdjoinRoot P_D` over a localization `ℤ[T][1/D]` where `P_D`
is monic, positive-degree, separable (`U_D * P_D + V_D * P_D' = 1`), and `c` maps to a unit. -/
lemma exists_adjoinRoot_away_lift {L : Type} [Field L] [CharZero L]
    (S₀ : Finset L) (c : Algebra.adjoin ℤ (S₀ : Set L)) (hc : c ≠ 0) :
    ∃ (T : Finset L) (D : MvPolynomial T ℤ)
      (P_D U_D V_D : Polynomial (Localization.Away D))
      (fD : Algebra.adjoin ℤ (S₀ : Set L) →+* AdjoinRoot P_D),
      D ≠ 0 ∧ P_D.Monic ∧ 0 < P_D.natDegree ∧
      U_D * P_D + V_D * Polynomial.derivative P_D = 1 ∧
      IsUnit (fD c) := by
  classical
  obtain ⟨T, hT_sub, hT_indep, hKT_frac, hfin_fn⟩ := exists_max_alg_indep S₀
  let KT : IntermediateField ℚ L := IntermediateField.adjoin ℚ (T : Set L)
  let K₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S₀ : Set L)
  have hKT_le : KT ≤ K₀ := IntermediateField.adjoin.mono ℚ _ _ (by exact_mod_cast hT_sub)
  let _ : Algebra KT K₀ := RingHom.toAlgebra (IntermediateField.inclusion hKT_le)
  have hfin : FiniteDimensional KT K₀ := hfin_fn hKT_le
  have : CharZero KT := RingHom.charZero_iff (algebraMap KT L).injective |>.mpr inferInstance
  obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element KT K₀
  let P : Polynomial KT := minpoly KT α
  have hα_int : IsIntegral KT α := Algebra.IsIntegral.isIntegral α
  have hP_monic : P.Monic := minpoly.monic hα_int
  have hP_irred : Irreducible P := minpoly.irreducible hα_int
  have hP_deg_pos : 0 < P.natDegree := minpoly.natDegree_pos hα_int
  have hP_sep : P.Separable := hP_irred.separable
  obtain ⟨U, V, hUV⟩ : IsCoprime P (Polynomial.derivative P) := hP_sep
  have hK₀_poly : ∀ x : K₀, ∃ Q : Polynomial KT, Polynomial.aeval α Q = x := by
    have : Fact (Irreducible P) := ⟨hP_irred⟩
    let liftP : AdjoinRoot P →+* K₀ :=
      AdjoinRoot.lift (algebraMap KT K₀) α (by
        rw [← Polynomial.aeval_def]; exact minpoly.aeval KT α)
    let rng_sf : Subfield K₀ :=
      { carrier := Set.range liftP
        zero_mem' := ⟨0, map_zero _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩
        neg_mem' := fun ⟨a, ha⟩ => ⟨-a, by rw [map_neg, ha]⟩
        mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [map_mul, ha, hb]⟩
        inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ _ _⟩ }
    let rng : IntermediateField KT K₀ :=
      IntermediateField.mk
        { rng_sf.toSubring with
          algebraMap_mem' := fun r => ⟨AdjoinRoot.of P r, AdjoinRoot.lift_of _⟩ }
        (fun _ hx => rng_sf.inv_mem hx)
    have htop : rng = ⊤ := by
      rw [eq_top_iff, ← hα_prim, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨AdjoinRoot.root P, AdjoinRoot.lift_root _⟩
    intro x
    obtain ⟨z, hz⟩ : x ∈ rng := htop ▸ trivial
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨Q, ?_⟩
    rw [← hz]
    exact (AdjoinRoot.lift_mk (h := _) Q).symm
  have hR_sub_K₀ : ∀ r : Algebra.adjoin ℤ (S₀ : Set L), (r : L) ∈ K₀ := by
    intro r
    have hle : Algebra.adjoin ℤ (S₀ : Set L) ≤ K₀.toSubalgebra.restrictScalars ℤ := by
      rw [Algebra.adjoin_le_iff]
      intro s hs
      exact IntermediateField.subset_adjoin ℚ _ hs
    exact hle r.2
  have hc_ne_L : (c : L) ≠ 0 := fun h0 => hc (Subtype.ext h0)
  let cinv : K₀ := (⟨(c : L), hR_sub_K₀ c⟩ : K₀)⁻¹
  choose Qs hQs using fun s : S₀ => hK₀_poly ⟨s.1, IntermediateField.subset_adjoin ℚ _ s.2⟩
  obtain ⟨Qinv, hQinv⟩ := hK₀_poly cinv
  let evalZ : MvPolynomial T ℤ →+* L :=
    (MvPolynomial.aeval (R := ℤ) (S₁ := L) (Subtype.val : T → L)).toRingHom
  have hevalZ_inj : Function.Injective evalZ := by
    intro p₁ p₂ h
    have hcompat : ∀ g : MvPolynomial T ℤ,
        MvPolynomial.aeval (R := ℚ) (S₁ := L) (Subtype.val : T → L)
          (MvPolynomial.map (Int.castRingHom ℚ) g) = evalZ g := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | monomial μ a => simp [evalZ, map_monomial, aeval_monomial]
      | add g₁ g₂ h₁ h₂ => simp [map_add, h₁, h₂]
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (hT_indep (by rw [hcompat, hcompat, h]))
  let coeffSet : Finset KT :=
    (Finset.range (P.natDegree + 1)).image P.coeff ∪
    (Finset.range (U.natDegree + 1)).image U.coeff ∪
    (Finset.range (V.natDegree + 1)).image V.coeff ∪
    (Finset.range (Qinv.natDegree + 1)).image Qinv.coeff ∪
    (Finset.univ : Finset S₀).biUnion (fun s => (Finset.range ((Qs s).natDegree + 1)).image (Qs s).coeff)
  choose numZ denZ hdenZ_ne hfrac_eq using hKT_frac
  let D : MvPolynomial T ℤ := ∏ x ∈ coeffSet, denZ x
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hdenZ_ne x
  let A_D := Localization.Away D
  have hevalZ_KT : ∀ g : MvPolynomial T ℤ, evalZ g ∈ KT := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial μ a =>
      simp only [evalZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine KT.mul_mem (by
        have : (algebraMap ℤ L) a = algebraMap ℚ L (a : ℚ) := by simp
        rw [this]; exact KT.algebraMap_mem _) (Subring.prod_mem KT.toSubring fun t _ =>
        Subring.pow_mem KT.toSubring (IntermediateField.subset_adjoin ℚ _ t.2) _)
    | add g₁ g₂ h₁ h₂ => rw [map_add]; exact KT.add_mem h₁ h₂
  let evalZ_KT : MvPolynomial T ℤ →+* KT :=
    { toFun := fun g => ⟨evalZ g, hevalZ_KT g⟩
      map_one' := Subtype.ext (map_one evalZ)
      map_mul' := fun a b => Subtype.ext (map_mul evalZ a b)
      map_zero' := Subtype.ext (map_zero evalZ)
      map_add' := fun a b => Subtype.ext (map_add evalZ a b) }
  have hevalZ_KT_inj : Function.Injective evalZ_KT := fun a b h =>
    hevalZ_inj (congrArg Subtype.val h)
  have hD_unit_KT : IsUnit (evalZ_KT D) :=
    isUnit_iff_ne_zero.mpr (fun h0 => hD_ne (hevalZ_KT_inj (by simpa using h0)))
  let φ_D : A_D →+* KT := IsLocalization.Away.lift D hD_unit_KT
  have hφ_D_mk' : ∀ (a : MvPolynomial T ℤ) (s : Submonoid.powers D),
      φ_D (IsLocalization.mk' A_D a s) * evalZ_KT s.1 = evalZ_KT a := by
    intro a s
    have hmap := congrArg φ_D (IsLocalization.mk'_spec' A_D a s)
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, mul_comm] at hmap
    exact hmap
  have hφ_D_inj : Function.Injective φ_D := by
    intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers D) x
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers D) y
    have h1 := hφ_D_mk' a₁ s₁
    have h2 := hφ_D_mk' a₂ s₂
    have heq : evalZ_KT (a₁ * s₂.1) = evalZ_KT (a₂ * s₁.1) := by
      rw [map_mul, map_mul, ← h1, ← h2, hxy]; ring
    have ha_eq : a₁ * s₂.1 = a₂ * s₁.1 := hevalZ_KT_inj heq
    rw [IsLocalization.mk'_eq_iff_eq, mul_comm s₂.1 a₁, mul_comm s₁.1 a₂]
    exact congrArg (algebraMap _ A_D) ha_eq
  have hcoeff_lift : ∀ x ∈ coeffSet, ∃ y : A_D, φ_D y = x := by
    intro x hx
    let D' : MvPolynomial T ℤ := ∏ z ∈ coeffSet.erase x, denZ z
    have hD_eq : denZ x * D' = D := Finset.mul_prod_erase coeffSet denZ hx
    refine ⟨IsLocalization.mk' A_D (numZ x * D') ⟨D, Submonoid.mem_powers D⟩, ?_⟩
    have hmk := hφ_D_mk' (numZ x * D') ⟨D, Submonoid.mem_powers D⟩
    apply mul_right_cancel₀ hD_unit_KT.ne_zero
    rw [hmk]
    apply Subtype.ext
    symm
    change (x : L) * evalZ D = evalZ (numZ x * D')
    rw [← hD_eq, map_mul, map_mul, ← mul_assoc]
    change ((x : L) * MvPolynomial.aeval (R := ℤ) (S₁ := L) (Subtype.val : T → L) (denZ x)) * evalZ D' =
      MvPolynomial.aeval (R := ℤ) (S₁ := L) (Subtype.val : T → L) (numZ x) * evalZ D'
    rw [hfrac_eq x]
  let liftC : KT → A_D := fun x =>
    if h : x ∈ coeffSet then Classical.choose (hcoeff_lift x h) else 0
  have hliftC : ∀ x ∈ coeffSet, φ_D (liftC x) = x := fun x hx => by
    simp only [liftC, dif_pos hx]
    exact Classical.choose_spec (hcoeff_lift x hx)
  let liftPoly (G : Polynomial KT) : Polynomial A_D :=
    ∑ k ∈ Finset.range (G.natDegree + 1), Polynomial.C (liftC (G.coeff k)) * Polynomial.X ^ k
  have hliftPoly_map : ∀ G : Polynomial KT,
      (∀ k ∈ Finset.range (G.natDegree + 1), G.coeff k ∈ coeffSet) →
      (liftPoly G).map φ_D = G := by
    intro G hG
    simp only [liftPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    conv_rhs => rw [G.as_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hliftC _ (hG k hk), Polynomial.C_mul_X_pow_eq_monomial]
  let P_D : Polynomial A_D :=
    (∑ k ∈ Finset.range P.natDegree, Polynomial.C (liftC (P.coeff k)) * Polynomial.X ^ k) +
      Polynomial.X ^ P.natDegree
  have hP_D_map : P_D.map φ_D = P := by
    simp only [P_D, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    conv_rhs => rw [P.as_sum_range, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_mem : P.coeff k ∈ coeffSet := by
        have hk' : k ∈ Finset.range (P.natDegree + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk'))))
      rw [hliftC _ hk_mem, Polynomial.C_mul_X_pow_eq_monomial]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, hP_monic.coeff_natDegree, map_one, one_mul]
  have hNT : Nontrivial A_D := ⟨⟨0, 1, fun h0 => by
    have h1 := congrArg φ_D h0
    rw [map_zero, map_one] at h1
    exact zero_ne_one h1⟩⟩
  have hP_D_monic : P_D.Monic := by
    have hlt : (∑ k ∈ Finset.range P.natDegree,
        Polynomial.C (liftC (P.coeff k)) * Polynomial.X ^ k).degree <
        (Polynomial.X ^ P.natDegree : Polynomial A_D).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr fun k hk => ?_
      rw [Finset.mem_range] at hk
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k _) ?_
      exact WithBot.coe_lt_coe.mpr hk
    exact (Polynomial.monic_X_pow P.natDegree).add_of_right hlt
  have hP_D_deg : P_D.natDegree = P.natDegree := by
    have h1 := hP_D_monic.natDegree_map φ_D
    rw [hP_D_map] at h1
    exact h1.symm
  let U_D := liftPoly U
  let V_D := liftPoly V
  let Qinv_D := liftPoly Qinv
  let Qs_D : S₀ → Polynomial A_D := fun s => liftPoly (Qs s)
  have hU_D_map : U_D.map φ_D = U := hliftPoly_map U fun k hk =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))))
  have hV_D_map : V_D.map φ_D = V := hliftPoly_map V fun k hk =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)))
  have hQinv_D_map : Qinv_D.map φ_D = Qinv := hliftPoly_map Qinv fun k hk =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  have hQs_D_map : ∀ s : S₀, (Qs_D s).map φ_D = Qs s := fun s =>
    hliftPoly_map (Qs s) fun k hk =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_image_of_mem _ hk⟩)
  have hUV_D : U_D * P_D + V_D * Polynomial.derivative P_D = 1 := by
    apply Polynomial.map_injective φ_D hφ_D_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      ← Polynomial.derivative_map, hU_D_map, hV_D_map, hP_D_map, hUV]
  let embD : AdjoinRoot P_D →+* K₀ :=
    AdjoinRoot.lift ((algebraMap KT K₀).comp φ_D) α (by
      rw [← Polynomial.eval₂_map, hP_D_map, ← Polynomial.aeval_def]
      exact minpoly.aeval KT α)
  have hembD_inj : Function.Injective embD := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [RingHom.mem_ker] at hx
    rw [Ideal.mem_bot]
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd hP_D_monic]
    have hr_eval : Polynomial.aeval α ((q %ₘ P_D).map φ_D) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have h1 := Polynomial.eval₂_modByMonic_eq_self_of_root (p := q) (q := P_D)
        (f := (algebraMap KT K₀).comp φ_D) (x := α) (by
          rw [← Polynomial.eval₂_map, hP_D_map, ← Polynomial.aeval_def]; exact minpoly.aeval KT α)
      rw [h1]
      simpa [embD, AdjoinRoot.lift_mk] using hx
    have hdvd : P ∣ (q %ₘ P_D).map φ_D := minpoly.dvd KT α hr_eval
    have hdeg_lt : ((q %ₘ P_D).map φ_D).degree < P.degree := by
      refine lt_of_le_of_lt Polynomial.degree_map_le ?_
      have hlt := Polynomial.degree_modByMonic_lt q hP_D_monic
      have hdeg_eq : P_D.degree = P.degree := by
        rw [Polynomial.degree_eq_natDegree hP_D_monic.ne_zero,
          Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_D_deg]
      exact hdeg_eq ▸ hlt
    have hmap0 : (q %ₘ P_D).map φ_D = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
    exact Polynomial.map_injective φ_D hφ_D_inj (by simpa using hmap0)
  have hS₀_in_range : ∀ s : S₀, (⟨s.1, IntermediateField.subset_adjoin ℚ _ s.2⟩ : K₀) ∈ Set.range embD := by
    intro s
    refine ⟨AdjoinRoot.mk P_D (Qs_D s), ?_⟩
    rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, hQs_D_map s, ← Polynomial.aeval_def, hQs s]
  have hR_in_range : ∀ r : Algebra.adjoin ℤ (S₀ : Set L),
      (⟨(r : L), hR_sub_K₀ r⟩ : K₀) ∈ Set.range embD := by
    intro r
    let R_sub : Subalgebra ℤ L :=
      { carrier := { y : L | ∃ hy : y ∈ K₀, (⟨y, hy⟩ : K₀) ∈ Set.range embD }
        zero_mem' := ⟨K₀.zero_mem, ⟨0, map_zero _⟩⟩
        one_mem' := ⟨K₀.one_mem, ⟨1, map_one _⟩⟩
        add_mem' := fun ⟨hx1, a, ha⟩ ⟨hy1, b, hb⟩ => ⟨K₀.add_mem hx1 hy1, ⟨a + b, by rw [map_add, ha, hb]; rfl⟩⟩
        mul_mem' := fun ⟨hx1, a, ha⟩ ⟨hy1, b, hb⟩ => ⟨K₀.mul_mem hx1 hy1, ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩⟩
        algebraMap_mem' := fun m => by
          have hm : algebraMap ℤ L m ∈ K₀ := by
            have : algebraMap ℤ L m = algebraMap ℚ L (m : ℚ) := by simp
            rw [this]; exact K₀.algebraMap_mem _
          refine ⟨hm, ⟨(m : AdjoinRoot P_D), ?_⟩⟩
          apply Subtype.ext
          rw [map_intCast]
          simp }
    have hle : Algebra.adjoin ℤ (S₀ : Set L) ≤ R_sub := by
      rw [Algebra.adjoin_le_iff]
      intro s hs
      exact ⟨IntermediateField.subset_adjoin ℚ _ hs, hS₀_in_range ⟨s, hs⟩⟩
    exact (hle r.2).2
  let fD : Algebra.adjoin ℤ (S₀ : Set L) →+* AdjoinRoot P_D :=
    { toFun := fun r => Classical.choose (hR_in_range r)
      map_one' := hembD_inj (by rw [Classical.choose_spec (hR_in_range 1), map_one]; rfl)
      map_mul' := fun x y => hembD_inj (by
        rw [map_mul, Classical.choose_spec (hR_in_range (x * y)),
          Classical.choose_spec (hR_in_range x), Classical.choose_spec (hR_in_range y)]
        rfl)
      map_zero' := hembD_inj (by rw [Classical.choose_spec (hR_in_range 0), map_zero]; rfl)
      map_add' := fun x y => hembD_inj (by
        rw [map_add, Classical.choose_spec (hR_in_range (x + y)),
          Classical.choose_spec (hR_in_range x), Classical.choose_spec (hR_in_range y)]
        rfl) }
  have hfD_c_unit : IsUnit (fD c) := by
    let cinvD : AdjoinRoot P_D := AdjoinRoot.mk P_D Qinv_D
    have hmul1 : fD c * cinvD = 1 := by
      apply hembD_inj
      rw [map_mul, map_one]
      change embD (Classical.choose (hR_in_range c)) * embD cinvD = 1
      rw [Classical.choose_spec (hR_in_range c)]
      have hcinv : embD cinvD = cinv := by
        rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, hQinv_D_map, ← Polynomial.aeval_def, hQinv]
      rw [hcinv]
      exact mul_inv_cancel₀ (fun h0 => hc_ne_L (congrArg Subtype.val h0))
    exact isUnit_iff_exists_inv.mpr ⟨cinvD, hmul1⟩
  exact ⟨T, D, P_D, U_D, V_D, fD, hD_ne, hP_D_monic, hP_D_deg ▸ hP_deg_pos, hUV_D, hfD_c_unit⟩

/-- Helper 7B.3: Specialize `AdjoinRoot P_D` over `ℤ[T][1/D]` to `S = AdjoinRoot P_N` over `ℤ[1/N]`
and reduce mod a large prime `p > B` to a finite family of characteristic-`p` fields with joint kernel `p * S`. -/
lemma specialize_adjoinRoot_mod_p {T R : Type} [Fintype T] [CommRing R]
    (D : MvPolynomial T ℤ) (hD_ne : D ≠ 0)
    (P_D U_D V_D : Polynomial (Localization.Away D))
    (hP_D_monic : P_D.Monic) (hP_D_deg_pos : 0 < P_D.natDegree)
    (hUV_D : U_D * P_D + V_D * Polynomial.derivative P_D = 1)
    (fD : R →+* AdjoinRoot P_D) (c : R) (hfD_c_unit : IsUnit (fD c)) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (S : Type) (_ : CommRing S)
      (f : R →+* S)
      (ι : Type) (_ : Fintype ι) (F : ι → Type) (_ : ∀ j, Field (F j)) (_ : ∀ j, CharP (F j) p)
      (π : ∀ j, S →+* F j) (j₀ : ι),
      B < p ∧
      (∀ s : S, (p : S) * s = 0 → s = 0) ∧
      (∀ s : S, (∀ j, π j s = 0) → ∃ t : S, s = (p : S) * t) ∧
      π j₀ (f c) ≠ 0 := by
  classical
  have hex_a : ∃ a : T → ℤ, MvPolynomial.eval a D ≠ 0 := by
    by_contra hall; push Not at hall
    exact hD_ne (MvPolynomial.funext fun a => by simpa using hall a)
  obtain ⟨a, haN⟩ := hex_a
  set N : ℤ := MvPolynomial.eval a D
  let A_N := Localization.Away N
  have hN_unit_AN : IsUnit (algebraMap ℤ A_N N) := IsLocalization.Away.algebraMap_isUnit N
  let sp : Localization.Away D →+* A_N :=
    IsLocalization.Away.lift D (g := (algebraMap ℤ A_N).comp (MvPolynomial.eval a))
      (by simpa [N] using hN_unit_AN)
  let P_N : Polynomial A_N := P_D.map sp
  let U_N : Polynomial A_N := U_D.map sp
  let V_N : Polynomial A_N := V_D.map sp
  have hP_N_monic : P_N.Monic := hP_D_monic.map sp
  have hN_unit_Q : IsUnit ((N : ℚ)) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr haN)
  let embQ : A_N →+* ℚ := IsLocalization.Away.lift N (g := Int.castRingHom ℚ) hN_unit_Q
  have hembQ_mk' : ∀ (m : ℤ) (s : Submonoid.powers N),
      embQ (IsLocalization.mk' A_N m s) * (s.1 : ℚ) = (m : ℚ) := by
    intro m s
    have hmap := congrArg embQ (IsLocalization.mk'_spec' A_N m s)
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, mul_comm] at hmap
    exact hmap
  have hembQ_inj : Function.Injective embQ := by
    intro x y hxy
    obtain ⟨⟨m₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) x
    obtain ⟨⟨m₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) y
    have h1 := hembQ_mk' m₁ s₁
    have h2 := hembQ_mk' m₂ s₂
    have heqQ : ((m₁ * s₂.1 : ℤ) : ℚ) = ((m₂ * s₁.1 : ℤ) : ℚ) := by
      push_cast; rw [← h1, ← h2, hxy]; ring
    have heqZ : m₁ * s₂.1 = m₂ * s₁.1 := Int.cast_injective heqQ
    rw [IsLocalization.mk'_eq_iff_eq, mul_comm s₂.1 m₁, mul_comm s₁.1 m₂]
    exact congrArg (algebraMap ℤ A_N) heqZ
  have hAN_nontriv : Nontrivial A_N := ⟨⟨0, 1, fun h0 => by
    have h1 := congrArg embQ h0
    rw [map_zero, map_one] at h1
    exact zero_ne_one h1⟩⟩
  have hP_N_deg : P_N.natDegree = P_D.natDegree := hP_D_monic.natDegree_map sp
  have hUV_N : U_N * P_N + V_N * Polynomial.derivative P_N = 1 := by
    have h := congrArg (Polynomial.map sp) hUV_D
    simpa [U_N, V_N, P_N, Polynomial.derivative_map] using h
  let S : Type := AdjoinRoot P_N
  let mapDS : AdjoinRoot P_D →+* S :=
    AdjoinRoot.lift ((AdjoinRoot.of P_N).comp sp) (AdjoinRoot.root P_N) (by
      rw [← Polynomial.eval₂_map, show P_D.map sp = P_N from rfl]
      exact AdjoinRoot.eval₂_root P_N)
  let f : R →+* S := mapDS.comp fD
  have hf_c_unit : IsUnit (f c) := hfD_c_unit.map mapDS
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max B N.natAbs + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hB_lt : B < p := by omega
  have hN_lt : N.natAbs < p := by omega
  have hp_ndvd_N : ¬ ((p : ℤ) ∣ N) := by
    intro hdvd
    have hnat_dvd : p ∣ N.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr haN) hnat_dvd
    omega
  have hN_unit_Zp : IsUnit ((N : ZMod p)) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    exact hp_ndvd_N ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h0)
  let red : A_N →+* ZMod p := IsLocalization.Away.lift N (g := Int.castRingHom (ZMod p)) hN_unit_Zp
  have hred_ker : ∀ x : A_N, red x = 0 → ∃ y : A_N, x = (p : A_N) * y := by
    intro x hx
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) x
    have hmap := congrArg red (IsLocalization.mk'_spec' A_N m s)
    rw [map_mul, hx, mul_zero, IsLocalization.Away.lift_eq] at hmap
    have hdvd : (p : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hmap.symm
    obtain ⟨k, rfl⟩ := hdvd
    refine ⟨IsLocalization.mk' A_N k s, ?_⟩
    rw [show (p : A_N) = algebraMap ℤ A_N (p : ℤ) by simp]
    have h1 : algebraMap ℤ A_N (p : ℤ) = IsLocalization.mk' A_N (p : ℤ) (1 : Submonoid.powers N) :=
      (IsLocalization.mk'_one (M := Submonoid.powers N) A_N (p : ℤ)).symm
    rw [h1, ← IsLocalization.mk'_mul, one_mul]
  have hp_nzd : ∀ s : S, (p : S) * s = 0 → s = 0 := by
    intro s hs
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective s
    let r := h %ₘ P_N
    have hmk_eq : AdjoinRoot.mk P_N h = AdjoinRoot.mk P_N r := by
      have hdiv := Polynomial.modByMonic_add_div h P_N
      rw [← hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [hmk_eq] at hs ⊢
    rw [show (p : S) = AdjoinRoot.mk P_N (Polynomial.C (p : A_N)) by simp, ← map_mul,
      AdjoinRoot.mk_eq_zero] at hs
    have hdeg_le_r : (Polynomial.C (p : A_N) * r).degree ≤ r.degree :=
      calc (Polynomial.C (p : A_N) * r).degree
          ≤ (Polynomial.C (p : A_N)).degree + r.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + r.degree := add_le_add Polynomial.degree_C_le (le_refl _)
        _ = r.degree := zero_add _
    have hdeg_lt : (Polynomial.C (p : A_N) * r).degree < P_N.degree :=
      lt_of_le_of_lt hdeg_le_r (Polynomial.degree_modByMonic_lt h hP_N_monic)
    have hpr0 : Polynomial.C (p : A_N) * r = 0 := by
      by_contra hne
      obtain ⟨q, hq⟩ := hs
      have hq0 : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
      have hdeg_le : P_N.degree ≤ (Polynomial.C (p : A_N) * r).degree := by
        have hqQ : q.map embQ ≠ 0 := fun h0 => hq0 (Polynomial.map_injective embQ hembQ_inj (by simpa using h0))
        have hPN_Q_deg : (P_N.map embQ).degree = P_N.degree := by
          rw [Polynomial.degree_eq_natDegree (hP_N_monic.map embQ).ne_zero,
            Polynomial.degree_eq_natDegree hP_N_monic.ne_zero, hP_N_monic.natDegree_map embQ]
        have hdeg_map : ((Polynomial.C (p : A_N) * r).map embQ).degree ≤ (Polynomial.C (p : A_N) * r).degree :=
          Polynomial.degree_map_le
        have hmul_deg : ((P_N.map embQ) * (q.map embQ)).degree = (P_N.map embQ).degree + (q.map embQ).degree :=
          Polynomial.degree_mul
        have hq_nonneg : (0 : WithBot ℕ) ≤ (q.map embQ).degree := Polynomial.zero_le_degree_iff.mpr hqQ
        rw [← hPN_Q_deg]
        calc (P_N.map embQ).degree = (P_N.map embQ).degree + 0 := (add_zero _).symm
          _ ≤ (P_N.map embQ).degree + (q.map embQ).degree := add_le_add (le_refl _) hq_nonneg
          _ = ((Polynomial.C (p : A_N) * r).map embQ).degree := by rw [← hmul_deg, ← Polynomial.map_mul, ← hq]
          _ ≤ (Polynomial.C (p : A_N) * r).degree := hdeg_map
      exact not_lt_of_ge hdeg_le hdeg_lt
    have hr0 : r = 0 := by
      ext k
      have hk := congrArg (fun g => g.coeff k) hpr0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hk
      apply hembQ_inj
      rw [Polynomial.coeff_zero, map_zero]
      have hkQ := congrArg embQ hk
      rw [map_mul, map_natCast, map_zero] at hkQ
      exact (mul_eq_zero.mp hkQ).resolve_left (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
    rw [hr0, map_zero]
  let P_p : Polynomial (ZMod p) := P_N.map red
  have hP_p_monic : P_p.Monic := hP_N_monic.map red
  have hP_p_deg : P_p.natDegree = P_D.natDegree := by
    rw [← hP_N_deg]; exact hP_N_monic.natDegree_map red
  have hP_p_sep : P_p.Separable := by
    refine ⟨U_N.map red, V_N.map red, ?_⟩
    have h := congrArg (Polynomial.map red) hUV_N
    simpa [P_p, Polynomial.derivative_map] using h
  have hP_p_sq : Squarefree P_p := hP_p_sep.squarefree
  obtain ⟨M, hM_prime, hM_ass⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors P_p hP_p_monic.ne_zero
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero] at hM_ass
    have hunit : IsUnit P_p := hM_ass.isUnit_iff.mp isUnit_one
    have hdeg0 : P_p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [hP_p_deg] at hdeg0
    exact hP_D_deg_pos.ne' hdeg0
  let ι : Type := { g : Polynomial (ZMod p) // g ∈ M.toFinset }
  have hι_ne : Nonempty ι := by
    obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hM_ne
    exact ⟨⟨g, Multiset.mem_toFinset.mpr hg⟩⟩
  let j₀ : ι := Classical.arbitrary ι
  have hι_irred : ∀ j : ι, Fact (Irreducible j.1) := fun j =>
    ⟨(hM_prime j.1 (Multiset.mem_toFinset.mp j.2)).irreducible⟩
  let F : ι → Type := fun j => AdjoinRoot j.1
  let instF : ∀ j : ι, Field (F j) := fun j =>
    let _ := hι_irred j; AdjoinRoot.instField
  let instCharP : ∀ j : ι, CharP (F j) p := fun j =>
    let _ := instF j
    (RingHom.charP_iff_charP (AdjoinRoot.of j.1) p).mp inferInstance
  let π : ∀ j : ι, S →+* F j := fun j =>
    AdjoinRoot.lift ((AdjoinRoot.of j.1).comp red) (AdjoinRoot.root j.1) (by
      rw [← Polynomial.eval₂_map]
      have hdvd : j.1 ∣ P_p :=
        dvd_trans (Multiset.dvd_prod (Multiset.mem_toFinset.mp j.2)) hM_ass.dvd
      obtain ⟨q, hq⟩ := hdvd
      change Polynomial.eval₂ (AdjoinRoot.of j.1) (AdjoinRoot.root j.1) P_p = 0
      rw [hq, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul])
  have hker : ∀ s : S, (∀ j : ι, π j s = 0) → ∃ t : S, s = (p : S) * t := by
    intro s hs
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective s
    let r := h %ₘ P_N
    have hmk_eq : AdjoinRoot.mk P_N h = AdjoinRoot.mk P_N r := by
      have hdiv := Polynomial.modByMonic_add_div h P_N
      rw [← hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [hmk_eq] at hs ⊢
    have hdvd_all : ∀ g ∈ M, g ∣ r.map red := by
      intro g hg
      let j : ι := ⟨g, Multiset.mem_toFinset.mpr hg⟩
      have hj0 := hs j
      change AdjoinRoot.lift ((AdjoinRoot.of g).comp red) (AdjoinRoot.root g) _ (AdjoinRoot.mk P_N r) = 0 at hj0
      rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map] at hj0
      have hmk0 : AdjoinRoot.mk g (r.map red) = 0 := by
        have hcomp : AdjoinRoot.lift (AdjoinRoot.of g) (AdjoinRoot.root g) (AdjoinRoot.eval₂_root g) =
            RingHom.id (AdjoinRoot g) := by
          apply AdjoinRoot.ringHom_ext
          · ext x; simp
          · simp
        have h2 := congrArg (fun φ => φ (AdjoinRoot.mk g (r.map red))) hcomp
        rw [AdjoinRoot.lift_mk, RingHom.id_apply] at h2
        rw [← h2, hj0]
      exact AdjoinRoot.mk_eq_zero.mp hmk0
    have hPp_dvd : P_p ∣ r.map red :=
      squarefree_prime_factors_dvd hP_p_sq M hM_prime hM_ass hdvd_all
    have hr_deg_lt : (r.map red).degree < P_p.degree := by
      refine lt_of_le_of_lt Polynomial.degree_map_le ?_
      have hlt := Polynomial.degree_modByMonic_lt h hP_N_monic
      have hdeg_eq : P_p.degree = P_N.degree := by
        rw [Polynomial.degree_eq_natDegree hP_p_monic.ne_zero,
          Polynomial.degree_eq_natDegree hP_N_monic.ne_zero, hP_p_deg, hP_N_deg]
      exact hdeg_eq.symm ▸ hlt
    have hr_map0 : r.map red = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hPp_dvd hr_deg_lt
    have hcoeff_dvd : ∀ k : ℕ, ∃ y : A_N, r.coeff k = (p : A_N) * y := by
      intro k
      apply hred_ker
      have hk := congrArg (fun g => g.coeff k) hr_map0
      simpa using hk
    choose yc hyc using hcoeff_dvd
    let r' : Polynomial A_N := ∑ k ∈ Finset.range (r.natDegree + 1), Polynomial.C (yc k) * Polynomial.X ^ k
    have hr_eq : r = Polynomial.C (p : A_N) * r' := by
      conv_lhs => rw [r.as_sum_range]
      simp only [r', Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, ← hyc k]
    refine ⟨AdjoinRoot.mk P_N r', ?_⟩
    rw [hr_eq, map_mul]
    simp
  have hj₀_ne : π j₀ (f c) ≠ 0 := by
    let _ := instF j₀
    exact (hf_c_unit.map (π j₀)).ne_zero
  exact ⟨p, inferInstance, S, inferInstance, f, ι, inferInstance, F, instF, instCharP, π, j₀,
    hB_lt, hp_nzd, hker, hj₀_ne⟩

/-- Given a finite subset `S₀` of a characteristic-zero field `L`, a nonzero element `c` of
`R = ℤ[S₀] ⊆ L`, and a bound `B : ℕ`, there exist a prime `p > B`, a commutative ring `S` in which
`p` is a non-zero-divisor, a ring hom `f : R →+* S`, and a finite family of characteristic-`p`
fields `F j` with ring homs `π j : S →+* F j` whose joint kernel is `p * S`, such that
`π j₀ (f c) ≠ 0` for some `j₀`. -/
theorem exists_good_specialization {L : Type} [Field L] [CharZero L]
    (S₀ : Finset L) (c : Algebra.adjoin ℤ (S₀ : Set L)) (hc : c ≠ 0) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (S : Type) (_ : CommRing S)
      (f : Algebra.adjoin ℤ (S₀ : Set L) →+* S)
      (ι : Type) (_ : Fintype ι) (F : ι → Type) (_ : ∀ j, Field (F j)) (_ : ∀ j, CharP (F j) p)
      (π : ∀ j, S →+* F j) (j₀ : ι),
      B < p ∧
      (∀ s : S, (p : S) * s = 0 → s = 0) ∧
      (∀ s : S, (∀ j, π j s = 0) → ∃ t : S, s = (p : S) * t) ∧
      π j₀ (f c) ≠ 0 := by
  obtain ⟨T, D, P_D, U_D, V_D, fD, hD_ne, hP_D_monic, hP_D_deg_pos, hUV_D, hfD_c_unit⟩ :=
    exists_adjoinRoot_away_lift S₀ c hc
  exact specialize_adjoinRoot_mod_p D hD_ne P_D U_D V_D hP_D_monic hP_D_deg_pos hUV_D fD c hfD_c_unit B

/- ## Section 8: Ultraproduct Gluing, Linear Algebra Surjectivity Lift, and Main Theorem -/

/- ### Section 8A: Ultraproduct Field -/

/-- Maximal ideal of the product `∀ i, k i` associated to an ultrafilter `U`. -/
def ultraIdeal {I : Type} (k : I → Type) [∀ i, Field (k i)] (U : Ultrafilter I) :
    Ideal (∀ i : I, k i) where
  carrier := { x | { i : I | x i = 0 } ∈ U }
  add_mem' := by
    intro a b ha hb
    refine Filter.mem_of_superset (Filter.inter_mem ha hb) fun i hi => ?_
    change a i + b i = 0
    rw [hi.1, hi.2, add_zero]
  zero_mem' := by
    change { i : I | (0 : k i) = 0 } ∈ U
    rw [show { i : I | (0 : k i) = 0 } = Set.univ from by ext i; simp]
    exact Filter.univ_mem
  smul_mem' := by
    intro c x hx
    refine Filter.mem_of_superset hx fun i hi => ?_
    change c i * x i = 0
    rw [hi, mul_zero]

lemma ultraIdeal_isMaximal {I : Type} (k : I → Type) [∀ i, Field (k i)] (U : Ultrafilter I) :
    (ultraIdeal k U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hemp : { i : I | (1 : k i) = 0 } = ∅ := by
      ext i; simp [one_ne_zero]
    change { i : I | (1 : k i) = 0 } ∈ U at h1
    rw [hemp] at h1
    exact Filter.empty_notMem (U : Filter I) h1
  · intro J x hle hx_not hxJ
    have hnot : { i : I | x i = 0 } ∉ U := hx_not
    have hcompl : ({ i : I | x i = 0 })ᶜ ∈ U := (Ultrafilter.compl_mem_iff_notMem).mpr hnot
    let y : ∀ i : I, k i := fun i => (x i)⁻¹
    let z : ∀ i : I, k i := 1 - y * x
    have hz : z ∈ ultraIdeal k U := by
      refine Filter.mem_of_superset hcompl fun i hi => ?_
      change (1 : k i) - (x i)⁻¹ * x i = 0
      rw [inv_mul_cancel₀ hi, sub_self]
    have h1 : (1 : ∀ i : I, k i) = z + y * x := by simp [z]
    rw [h1]
    exact J.add_mem (hle hz) (J.mul_mem_left y hxJ)

/-- Ultraproduct field `(∀ i, k i) ⧸ ultraIdeal k U`, staying in `Type` (`Type 0`). -/
abbrev UltraField {I : Type} (k : I → Type) [∀ i, Field (k i)] (U : Ultrafilter I) : Type :=
  (∀ i : I, k i) ⧸ ultraIdeal k U

noncomputable instance ultraFieldField {I : Type} (k : I → Type) [∀ i, Field (k i)]
    (U : Ultrafilter I) : Field (UltraField k U) :=
  let _ := ultraIdeal_isMaximal k U
  Ideal.Quotient.field (ultraIdeal k U)

lemma ultraMk_eq_zero_iff {I : Type} {k : I → Type} [∀ i, Field (k i)] {U : Ultrafilter I}
    (x : ∀ i : I, k i) :
    Ideal.Quotient.mk (ultraIdeal k U) x = 0 ↔ { i : I | x i = 0 } ∈ U :=
  Ideal.Quotient.eq_zero_iff_mem

lemma ultraMk_eq_iff {I : Type} {k : I → Type} [∀ i, Field (k i)] {U : Ultrafilter I}
    (x y : ∀ i : I, k i) :
    Ideal.Quotient.mk (ultraIdeal k U) x = Ideal.Quotient.mk (ultraIdeal k U) y ↔
      { i : I | x i = y i } ∈ U := by
  rw [← sub_eq_zero, ← map_sub, ultraMk_eq_zero_iff]
  have heq : { i : I | (x - y) i = 0 } = { i : I | x i = y i } := by
    ext i; exact sub_eq_zero
  rw [heq]

lemma ultraField_charZero {I : Type} {k : I → Type} [∀ i, Field (k i)] {U : Ultrafilter I}
    (p : I → ℕ) [∀ i, CharP (k i) (p i)] (hp_unb : ∀ B : ℕ, { i : I | B < p i } ∈ U) :
    CharZero (UltraField k U) := by
  refine charZero_of_inj_zero fun m hm => ?_
  by_contra hm0
  have hcast : (m : UltraField k U) = Ideal.Quotient.mk (ultraIdeal k U) (fun i => (m : k i)) := by
    rw [← map_natCast (Ideal.Quotient.mk (ultraIdeal k U)) m]
    rfl
  rw [hcast, ultraMk_eq_zero_iff] at hm
  have hinter : ({ i : I | (m : k i) = 0 } ∩ { i : I | m < p i }) ∈ U :=
    Filter.inter_mem hm (hp_unb m)
  obtain ⟨i, hi_zero, hi_lt⟩ := Filter.nonempty_of_mem hinter
  have hdvd : p i ∣ m := (CharP.cast_eq_zero_iff (k i) (p i) m).mp hi_zero
  have hle : p i ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  exact not_lt_of_ge hle hi_lt

/- ### Section 8B: Uniform-Degree Polynomial Gluing -/

/-- Finite set of all `2n`-variable monomial exponents of total degree at most `D`. -/
noncomputable def monosUpTo (n D : ℕ) : Finset ((Fin n ⊕ Fin n) →₀ ℕ) :=
  ((Finset.univ : Finset ((Fin n ⊕ Fin n) → Fin (D + 1))).image
    (fun e => Finsupp.equivFunOnFinite.symm (fun v => (e v).val))).filter
      (fun μ => μ.sum (fun _ m => m) ≤ D)

lemma mem_monosUpTo_iff {n D : ℕ} {μ : (Fin n ⊕ Fin n) →₀ ℕ} :
    μ ∈ monosUpTo n D ↔ μ.sum (fun _ m => m) ≤ D := by
  simp only [monosUpTo, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hle
  have hv_lt : ∀ v : Fin n ⊕ Fin n, μ v < D + 1 := fun v => by
    have h1 : μ v ≤ μ.sum (fun _ m => m) := by
      by_cases hv : v ∈ μ.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
    omega
  refine ⟨fun v => ⟨μ v, hv_lt v⟩, ?_⟩
  ext v
  simp

lemma support_subset_monosUpTo {R : Type*} [CommRing R] {n D : ℕ}
    {f : MvPolynomial (Fin n ⊕ Fin n) R} (hf : f.totalDegree ≤ D) :
    f.support ⊆ monosUpTo n D := by
  intro μ hμ
  rw [mem_monosUpTo_iff]
  exact le_trans (Finset.le_sup (f := fun s : (Fin n ⊕ Fin n) →₀ ℕ => s.sum (fun _ m => m)) hμ) hf

lemma coeff_eq_zero_of_notMem_monosUpTo {R : Type*} [CommRing R] {n D : ℕ}
    {f : MvPolynomial (Fin n ⊕ Fin n) R} (hf : f.totalDegree ≤ D)
    {μ : (Fin n ⊕ Fin n) →₀ ℕ} (hμ : μ ∉ monosUpTo n D) :
    coeff μ f = 0 := by
  by_contra hne
  exact hμ (support_subset_monosUpTo hf (mem_support_iff.mpr hne))

lemma eq_sum_monosUpTo {R : Type*} [CommRing R] {n D : ℕ}
    {f : MvPolynomial (Fin n ⊕ Fin n) R} (hf : f.totalDegree ≤ D) :
    f = ∑ μ ∈ monosUpTo n D, monomial μ (coeff μ f) := by
  conv_lhs => rw [f.as_sum]
  refine Finset.sum_subset (support_subset_monosUpTo hf) fun μ _ hnot => ?_
  rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]

/-- Glue a uniformly degree-bounded family of polynomials `g i` into a polynomial over `UltraField k U`. -/
noncomputable def glue {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n : ℕ} (D : ℕ) (g : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)) :
    MvPolynomial (Fin n ⊕ Fin n) (UltraField k U) :=
  ∑ μ ∈ monosUpTo n D, monomial μ (Ideal.Quotient.mk (ultraIdeal k U) (fun i => coeff μ (g i)))

lemma coeff_glue {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n : ℕ} (D : ℕ) (g : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i))
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    coeff μ (glue U D g) =
      if μ ∈ monosUpTo n D then Ideal.Quotient.mk (ultraIdeal k U) (fun i => coeff μ (g i)) else 0 := by
  classical
  simp only [glue, coeff_sum, coeff_monomial]
  by_cases hμ : μ ∈ monosUpTo n D
  · rw [if_pos hμ, Finset.sum_eq_single μ]
    · simp
    · intro τ _ hne; exact if_neg hne
    · intro hnot; exact absurd hμ hnot
  · rw [if_neg hμ]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    exact if_neg (fun (hEq : τ = μ) => hμ (hEq ▸ hτ))

lemma coeff_glue_of_deg {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} {g : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (hg : ∀ i, (g i).totalDegree ≤ D) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    coeff μ (glue U D g) = Ideal.Quotient.mk (ultraIdeal k U) (fun i => coeff μ (g i)) := by
  rw [coeff_glue]
  split_ifs with hμ
  · rfl
  · symm
    rw [ultraMk_eq_zero_iff]
    have hall : { i : I | coeff μ (g i) = 0 } = Set.univ := by
      ext i
      simp only [Set.mem_univ, iff_true]
      exact coeff_eq_zero_of_notMem_monosUpTo (hg i) hμ
    rw [hall]
    exact Filter.univ_mem

lemma glue_eq_of_deg {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D₁ D₂ : ℕ} {g : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (h₁ : ∀ i, (g i).totalDegree ≤ D₁) (h₂ : ∀ i, (g i).totalDegree ≤ D₂) :
    glue U D₁ g = glue U D₂ g := by
  ext μ
  rw [coeff_glue_of_deg U h₁, coeff_glue_of_deg U h₂]

lemma totalDegree_glue_le {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} (g : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)) :
    (glue U D g).totalDegree ≤ D := by
  refine Finset.sup_le fun μ hμ => ?_
  have hmem : μ ∈ monosUpTo n D := by
    by_contra hnot
    have hc := coeff_glue U D g μ
    rw [if_neg hnot] at hc
    exact mem_support_iff.mp hμ hc
  exact mem_monosUpTo_iff.mp hmem

lemma glue_add {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} {g₁ g₂ : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (h₁ : ∀ i, (g₁ i).totalDegree ≤ D) (h₂ : ∀ i, (g₂ i).totalDegree ≤ D) :
    glue U D (fun i => g₁ i + g₂ i) = glue U D g₁ + glue U D g₂ := by
  have h12 : ∀ i, (g₁ i + g₂ i).totalDegree ≤ D := fun i =>
    le_trans (totalDegree_add _ _) (max_le (h₁ i) (h₂ i))
  ext μ
  rw [coeff_add, coeff_glue_of_deg U h12, coeff_glue_of_deg U h₁, coeff_glue_of_deg U h₂, ← map_add]
  congr 1

lemma glue_sub {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} {g₁ g₂ : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (h₁ : ∀ i, (g₁ i).totalDegree ≤ D) (h₂ : ∀ i, (g₂ i).totalDegree ≤ D) :
    glue U D (fun i => g₁ i - g₂ i) = glue U D g₁ - glue U D g₂ := by
  have h12 : ∀ i, (g₁ i - g₂ i).totalDegree ≤ D := fun i =>
    le_trans (totalDegree_sub _ _) (max_le (h₁ i) (h₂ i))
  ext μ
  rw [coeff_sub, coeff_glue_of_deg U h12, coeff_glue_of_deg U h₁, coeff_glue_of_deg U h₂, ← map_sub]
  congr 1

lemma glue_sum {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i))
    (hg : ∀ a ∈ s, ∀ i, (g a i).totalDegree ≤ D) :
    glue U D (fun i => ∑ a ∈ s, g a i) = ∑ a ∈ s, glue U D (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext μ
    rw [Finset.sum_empty, coeff_zero, coeff_glue_of_deg U (fun i => by simp)]
    simp only [Finset.sum_empty, coeff_zero]
    exact map_zero _
  | insert a t ha ih =>
    have hta : ∀ i, (g a i).totalDegree ≤ D := hg a (Finset.mem_insert_self a t)
    have htt : ∀ i, (∑ b ∈ t, g b i).totalDegree ≤ D := fun i =>
      le_trans (totalDegree_finsetSum t _) (Finset.sup_le fun b hb =>
        hg b (Finset.mem_insert_of_mem hb) i)
    simp only [Finset.sum_insert ha]
    rw [glue_add U hta htt, ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]

lemma glue_mul {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D₁ D₂ : ℕ} {g₁ g₂ : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (h₁ : ∀ i, (g₁ i).totalDegree ≤ D₁) (h₂ : ∀ i, (g₂ i).totalDegree ≤ D₂) :
    glue U (D₁ + D₂) (fun i => g₁ i * g₂ i) = glue U D₁ g₁ * glue U D₂ g₂ := by
  have h12 : ∀ i, (g₁ i * g₂ i).totalDegree ≤ D₁ + D₂ := fun i =>
    le_trans (totalDegree_mul _ _) (Nat.add_le_add (h₁ i) (h₂ i))
  ext μ
  rw [coeff_glue_of_deg U h12, coeff_mul]
  have hsum : (fun i => coeff μ (g₁ i * g₂ i)) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
        (fun i => coeff x.1 (g₁ i)) * (fun i => coeff x.2 (g₂ i)) := by
    funext i
    rw [coeff_mul, Finset.sum_apply]
    rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, coeff_glue_of_deg U h₁, coeff_glue_of_deg U h₂]

lemma glue_C {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} (c : ∀ i : I, k i) :
    glue U D (fun i => (C (c i) : MvPolynomial (Fin n ⊕ Fin n) (k i))) =
      C (Ideal.Quotient.mk (ultraIdeal k U) c) := by
  have hdeg : ∀ i, (C (c i) : MvPolynomial (Fin n ⊕ Fin n) (k i)).totalDegree ≤ D := fun i => by
    rw [totalDegree_C]; exact Nat.zero_le D
  ext μ
  rw [coeff_glue_of_deg U hdeg, coeff_C]
  by_cases hμ : 0 = μ
  · subst hμ
    rw [if_pos rfl]
    congr 1; funext i; simp [coeff_C]
  · rw [if_neg hμ]
    have h0 : (fun i => coeff μ (C (c i) : MvPolynomial (Fin n ⊕ Fin n) (k i))) = 0 := by
      funext i; rw [coeff_C, if_neg hμ]; rfl
    rw [h0, map_zero]

lemma totalDegree_X_le_one {R : Type*} [CommRing R] {n : ℕ} (v : Fin n ⊕ Fin n) :
    (X v : MvPolynomial (Fin n ⊕ Fin n) R).totalDegree ≤ 1 := by
  rw [X]
  exact le_trans (totalDegree_monomial_le (Finsupp.single v 1) (1 : R)) (by simp)

lemma glue_X {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} (hD : 1 ≤ D) (v : Fin n ⊕ Fin n) :
    glue U D (fun i => (X v : MvPolynomial (Fin n ⊕ Fin n) (k i))) = X v := by
  have hdeg : ∀ i, (X v : MvPolynomial (Fin n ⊕ Fin n) (k i)).totalDegree ≤ D := fun i =>
    le_trans (totalDegree_X_le_one v) hD
  ext μ
  rw [coeff_glue_of_deg U hdeg, X, coeff_monomial]
  by_cases hμ : Finsupp.single v 1 = μ
  · rw [if_pos hμ]
    have h1 : (fun i => coeff μ (X v : MvPolynomial (Fin n ⊕ Fin n) (k i))) = 1 := by
      funext i; rw [X, coeff_monomial, if_pos hμ]; rfl
    rw [h1, map_one]
  · rw [if_neg hμ]
    have h0 : (fun i => coeff μ (X v : MvPolynomial (Fin n ⊕ Fin n) (k i))) = 0 := by
      funext i; rw [X, coeff_monomial, if_neg hμ]; rfl
    rw [h0, map_zero]

lemma totalDegree_pderiv_le' {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n ⊕ Fin n) (f : MvPolynomial (Fin n ⊕ Fin n) R) :
    (pderiv v f).totalDegree ≤ f.totalDegree := by
  rcases totalDegree_pderiv_le v f with h | h
  · omega
  · rw [h, totalDegree_zero]; exact Nat.zero_le _

lemma glue_pderiv {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} (v : Fin n ⊕ Fin n) {g : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    pderiv v (glue U D g) = glue U D (fun i => pderiv v (g i)) := by
  have hpd : ∀ i, (pderiv v (g i)).totalDegree ≤ D := fun i =>
    le_trans (totalDegree_pderiv_le' v (g i)) (hg i)
  ext μ
  rw [coeff_pderiv, coeff_glue_of_deg U hg, coeff_glue_of_deg U hpd]
  have hcast : ((μ v : UltraField k U) + 1) =
      Ideal.Quotient.mk (ultraIdeal k U) (fun i => ((μ v : k i) + 1)) := by
    rw [← map_natCast (Ideal.Quotient.mk (ultraIdeal k U)),
      ← map_one (Ideal.Quotient.mk (ultraIdeal k U)), ← map_add]
    rfl
  rw [hcast, ← map_mul]
  congr 1; funext i
  exact (coeff_pderiv (g i) μ).symm

lemma glue_poissonBracket {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D₁ D₂ : ℕ} {g₁ g₂ : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (h₁ : ∀ i, (g₁ i).totalDegree ≤ D₁) (h₂ : ∀ i, (g₂ i).totalDegree ≤ D₂) :
    poissonBracket (glue U D₁ g₁) (glue U D₂ g₂) =
      glue U (D₁ + D₂) (fun i => poissonBracket (g₁ i) (g₂ i)) := by
  unfold poissonBracket
  rw [glue_sum U Finset.univ]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : ∀ v i, (pderiv v (g₁ i)).totalDegree ≤ D₁ := fun v i =>
      le_trans (totalDegree_pderiv_le' v _) (h₁ i)
    have hd2 : ∀ v i, (pderiv v (g₂ i)).totalDegree ≤ D₂ := fun v i =>
      le_trans (totalDegree_pderiv_le' v _) (h₂ i)
    rw [glue_pderiv U _ h₁, glue_pderiv U _ h₂, glue_pderiv U _ h₁, glue_pderiv U _ h₂,
      ← glue_mul U (hd1 _ ) (hd2 _), ← glue_mul U (hd1 _) (hd2 _), ← glue_sub U]
    · intro i; exact le_trans (totalDegree_mul _ _) (Nat.add_le_add (hd1 _ i) (hd2 _ i))
    · intro i; exact le_trans (totalDegree_mul _ _) (Nat.add_le_add (hd1 _ i) (hd2 _ i))
  · intro j _ i
    refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_mul _ _)
        (Nat.add_le_add (le_trans (totalDegree_pderiv_le' _ _) (h₁ i))
          (le_trans (totalDegree_pderiv_le' _ _) (h₂ i)))
    · exact le_trans (totalDegree_mul _ _)
        (Nat.add_le_add (le_trans (totalDegree_pderiv_le' _ _) (h₁ i))
          (le_trans (totalDegree_pderiv_le' _ _) (h₂ i)))

lemma totalDegree_finsupp_prod_le {R : Type*} [CommRing R] {n D₀ : ℕ}
    (F : (Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) R)
    (hF : ∀ v, (F v).totalDegree ≤ D₀) (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    (μ.prod fun v m => F v ^ m).totalDegree ≤ μ.sum (fun _ m => m) * D₀ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ₁ μ₂ ih₁ ih₂ =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_mul]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add ih₁ ih₂)
  | single v m =>
    rw [Finsupp.prod_single_index (h := fun v m => F v ^ m) (pow_zero _),
      Finsupp.sum_single_index rfl]
    exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left m (hF v))

lemma totalDegree_aeval_le {R : Type*} [CommRing R] {n D₀ : ℕ}
    (F : (Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) R)
    (hF : ∀ v, (F v).totalDegree ≤ D₀) (h : MvPolynomial (Fin n ⊕ Fin n) R) :
    (MvPolynomial.aeval F h).totalDegree ≤ h.totalDegree * D₀ := by
  conv_lhs => rw [h.as_sum, map_sum]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun μ hμ => ?_)
  rw [aeval_monomial]
  have hcmul : (algebraMap R (MvPolynomial (Fin n ⊕ Fin n) R) (coeff μ h) *
      μ.prod fun v m => F v ^ m).totalDegree ≤ (μ.prod fun v m => F v ^ m).totalDegree := by
    refine le_trans (totalDegree_mul _ _) ?_
    rw [show (algebraMap R (MvPolynomial (Fin n ⊕ Fin n) R)) (coeff μ h) = C (coeff μ h) from rfl,
      totalDegree_C, zero_add]
  exact le_trans hcmul (le_trans (totalDegree_finsupp_prod_le F hF μ)
    (Nat.mul_le_mul_right D₀
      (Finset.le_sup (f := fun s : (Fin n ⊕ Fin n) →₀ ℕ => s.sum (fun _ m => m)) hμ)))

lemma glue_aeval {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D D₀ : ℕ}
    (F : ∀ i : I, (Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) (k i))
    (hF : ∀ i v, (F i v).totalDegree ≤ D₀)
    (h : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i))
    (hh : ∀ i, (h i).totalDegree ≤ D) :
    MvPolynomial.aeval (fun v => glue U D₀ (fun i => F i v)) (glue U D h) =
      glue U (D * D₀) (fun i => MvPolynomial.aeval (F i) (h i)) := by
  have hprod_all : ∀ μ : (Fin n ⊕ Fin n) →₀ ℕ,
      (μ.prod fun v m => glue U D₀ (fun i => F i v) ^ m) =
      glue U (μ.sum (fun _ m => m) * D₀) (fun i => μ.prod fun v m => F i v ^ m) := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero =>
      simp only [Finsupp.prod_zero_index, Finsupp.sum_zero_index, zero_mul]
      have h1 := glue_C U (n := n) (D := 0) (fun i : I => (1 : k i))
      have h1' : (fun i : I => (1 : k i)) = 1 := rfl
      rw [h1', map_one, map_one] at h1
      simpa using h1.symm
    | add μ₁ μ₂ ih₁ ih₂ =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_mul, ih₁, ih₂,
        ← glue_mul U (fun i => totalDegree_finsupp_prod_le (F i) (hF i) μ₁)
          (fun i => totalDegree_finsupp_prod_le (F i) (hF i) μ₂)]
      congr 1; funext i
      exact (Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)).symm
    | single v m =>
      rw [Finsupp.prod_single_index (h := fun v m => glue U D₀ (fun i => F i v) ^ m) (pow_zero _),
        Finsupp.sum_single_index rfl]
      have hpow : ∀ m : ℕ, glue U D₀ (fun i => F i v) ^ m =
          glue U (m * D₀) (fun i => F i v ^ m) := by
        intro m
        induction m with
        | zero =>
          simp only [pow_zero, zero_mul]
          have h1 := glue_C U (n := n) (D := 0) (fun i : I => (1 : k i))
          have h1' : (fun i : I => (1 : k i)) = 1 := rfl
          rw [h1', map_one, map_one] at h1
          simpa using h1.symm
        | succ m ihm =>
          rw [pow_succ, ihm, ← glue_mul U (fun i => le_trans (totalDegree_pow _ _)
            (Nat.mul_le_mul_left m (hF i v))) (fun i => hF i v)]
          have hadd : m * D₀ + D₀ = (m + 1) * D₀ := by ring
          rw [hadd]
          exact congrArg (glue U ((m + 1) * D₀)) (funext fun i => (pow_succ (F i v) m).symm)
      rw [hpow m]
      congr 1; funext i
      exact (Finsupp.prod_single_index (h := fun v m => F i v ^ m) (pow_zero _)).symm
  have hmon : ∀ μ : (Fin n ⊕ Fin n) →₀ ℕ, μ ∈ monosUpTo n D → ∀ c : ∀ i : I, k i,
      MvPolynomial.aeval (fun v => glue U D₀ (fun i => F i v))
        (monomial μ (Ideal.Quotient.mk (ultraIdeal k U) c)) =
      glue U (D * D₀) (fun i => MvPolynomial.aeval (F i) (monomial μ (c i))) := by
    intro μ hμ c
    rw [aeval_monomial, hprod_all μ]
    have hCeq : algebraMap (UltraField k U) (MvPolynomial (Fin n ⊕ Fin n) (UltraField k U))
        (Ideal.Quotient.mk (ultraIdeal k U) c) = glue U 0 (fun i => C (c i)) :=
      (glue_C U (n := n) (D := 0) c).symm
    rw [hCeq, ← glue_mul U (fun i => by rw [totalDegree_C])
      (fun i => totalDegree_finsupp_prod_le (F i) (hF i) μ), zero_add]
    have hdeg1 : ∀ i, (C (c i) * μ.prod fun v m => F i v ^ m).totalDegree ≤ μ.sum (fun _ m => m) * D₀ :=
      fun i => le_trans (totalDegree_mul _ _) (by
        rw [totalDegree_C, zero_add]; exact totalDegree_finsupp_prod_le (F i) (hF i) μ)
    have hdeg2 : ∀ i, (C (c i) * μ.prod fun v m => F i v ^ m).totalDegree ≤ D * D₀ := fun i =>
      le_trans (hdeg1 i) (Nat.mul_le_mul_right D₀ (mem_monosUpTo_iff.mp hμ))
    rw [glue_eq_of_deg U hdeg1 hdeg2]
    congr 1; funext i
    rw [aeval_monomial]; rfl
  conv_lhs =>
    rw [show glue U D h = ∑ μ ∈ monosUpTo n D,
      monomial μ (Ideal.Quotient.mk (ultraIdeal k U) (fun i => coeff μ (h i))) from rfl, map_sum]
  have hsum_eq : ∑ μ ∈ monosUpTo n D,
      MvPolynomial.aeval (fun v => glue U D₀ (fun i => F i v))
        (monomial μ (Ideal.Quotient.mk (ultraIdeal k U) (fun i => coeff μ (h i)))) =
      ∑ μ ∈ monosUpTo n D,
        glue U (D * D₀) (fun i => MvPolynomial.aeval (F i) (monomial μ (coeff μ (h i)))) :=
    Finset.sum_congr rfl fun μ hμ => hmon μ hμ (fun i => coeff μ (h i))
  rw [hsum_eq, ← glue_sum U (monosUpTo n D)]
  · congr 1; funext i
    rw [← map_sum, ← eq_sum_monosUpTo (hh i)]
  · intro μ hμ i
    have hdeg := totalDegree_aeval_le (F i) (hF i) (monomial μ (coeff μ (h i)))
    refine le_trans hdeg (Nat.mul_le_mul_right D₀ ?_)
    exact le_trans (totalDegree_monomial_le μ (coeff μ (h i))) (mem_monosUpTo_iff.mp hμ)

lemma glue_eq_iff_eventually {I : Type} {k : I → Type} [∀ i, Field (k i)] (U : Ultrafilter I)
    {n D : ℕ} {g₁ g₂ : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i)}
    (h₁ : ∀ i, (g₁ i).totalDegree ≤ D) (h₂ : ∀ i, (g₂ i).totalDegree ≤ D) :
    glue U D g₁ = glue U D g₂ ↔ { i : I | g₁ i = g₂ i } ∈ U := by
  constructor
  · intro hEq
    have hcoeff : ∀ μ ∈ monosUpTo n D, { i : I | coeff μ (g₁ i) = coeff μ (g₂ i) } ∈ U := by
      intro μ _
      have hc := congrArg (coeff μ) hEq
      rw [coeff_glue_of_deg U h₁, coeff_glue_of_deg U h₂, ultraMk_eq_iff] at hc
      exact hc
    have hinter : (⋂ μ ∈ monosUpTo n D, { i : I | coeff μ (g₁ i) = coeff μ (g₂ i) }) ∈ U :=
      (Filter.biInter_finset_mem (monosUpTo n D)).mpr hcoeff
    refine Filter.mem_of_superset hinter fun i hi => ?_
    ext μ
    by_cases hμ : μ ∈ monosUpTo n D
    · exact (Set.mem_iInter₂.mp hi μ hμ)
    · rw [coeff_eq_zero_of_notMem_monosUpTo (h₁ i) hμ, coeff_eq_zero_of_notMem_monosUpTo (h₂ i) hμ]
  · intro hev
    ext μ
    rw [coeff_glue_of_deg U h₁, coeff_glue_of_deg U h₂, ultraMk_eq_iff]
    exact Filter.mem_of_superset hev fun i (hi : g₁ i = g₂ i) => by
      change coeff μ (g₁ i) = coeff μ (g₂ i); rw [hi]

/- ### Section 8C: Linear Algebra Surjectivity Lift and Degree Bounds -/

lemma weylBaseChange_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}
    (g₁ : R →+* S) (g₂ : S →+* T) (φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n)) :
    weylBaseChange (g₂.comp g₁) φ = weylBaseChange g₂ (weylBaseChange g₁ φ) := by
  apply weyl_algHom_ext
  intro v
  simp only [weylBaseChange, weylLift_of]
  rw [weylMap_comp]

lemma weylDeg_pow_le {R : Type*} [CommRing R] {n : ℕ} (a : WeylAlgebra R (Fin n)) (m : ℕ) :
    weylDeg (a ^ m) ≤ m * weylDeg a := by
  induction m with
  | zero =>
    rw [pow_zero, zero_mul]
    exact le_of_eq (by
      unfold weylDeg
      have h1 : pbwEquiv R (1 : WeylAlgebra R (Fin n)) = 1 := by
        have := pbwEquiv_pbwMonomial R (0 : (Fin n ⊕ Fin n) →₀ ℕ)
        simpa [pbwMonomial, monoProd_zero] using this
      rw [h1, totalDegree_one])
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (weylDeg_mul_le _ _) (Nat.add_le_add_right ih _)

lemma weylDeg_end_pbwMonomial_le {R : Type*} [CommRing R] {n D₀ : ℕ}
    (φ : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n))
    (hD₀ : ∀ v, weylDeg (φ (WeylAlgebra.of R v)) ≤ D₀)
    (μ : (Fin n ⊕ Fin n) →₀ ℕ) :
    weylDeg (φ (pbwMonomial R μ)) ≤ μ.sum (fun _ m => m) * D₀ := by
  have hlist : ∀ (l : List (Fin n)) (ι : Fin n → Fin n ⊕ Fin n) (e : Fin n → ℕ),
      weylDeg (φ (listMonoProd l (fun i => WeylAlgebra.of R (ι i)) e)) ≤
        (l.map e).sum * D₀ := by
    intro l ι e
    induction l with
    | nil =>
      rw [listMonoProd_nil, map_one, List.map_nil, List.sum_nil, zero_mul]
      exact le_trans (weylDeg_pow_le (1 : WeylAlgebra R (Fin n)) 0) (by simp)
    | cons i t ih =>
      rw [listMonoProd_cons, map_mul, map_pow, List.map_cons, List.sum_cons, add_mul]
      exact le_trans (weylDeg_mul_le _ _) (Nat.add_le_add
        (le_trans (weylDeg_pow_le _ _) (Nat.mul_le_mul_left (e i) (hD₀ (ι i)))) ih)
  unfold pbwMonomial monoProd
  rw [map_mul]
  refine le_trans (weylDeg_mul_le _ _) ?_
  have h1 := hlist (List.finRange n) Sum.inr (fun i => μ (Sum.inr i))
  have h2 := hlist (List.finRange n) Sum.inl (fun i => μ (Sum.inl i))
  refine le_trans (Nat.add_le_add h1 h2) ?_
  rw [← add_mul]
  refine Nat.mul_le_mul_right D₀ ?_
  have hfin : ∀ g : Fin n → ℕ, (List.finRange n |>.map g).sum = ∑ i : Fin n, g i := fun g => by
    rw [Fin.sum_univ_def]
  have hsum_eq : (List.finRange n |>.map (fun i => μ (Sum.inr i))).sum +
      (List.finRange n |>.map (fun i => μ (Sum.inl i))).sum = μ.sum (fun _ m => m) := by
    rw [hfin, hfin, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type, add_comm]
  exact le_of_eq hsum_eq

lemma weyl_surjective_of_of_mem_range {L : Type*} [Field L] {n : ℕ}
    (φ : WeylAlgebra L (Fin n) →ₐ[L] WeylAlgebra L (Fin n))
    (hgen : ∀ v : Fin n ⊕ Fin n, WeylAlgebra.of L v ∈ Set.range φ) :
    Function.Surjective φ := by
  let g : (Fin n ⊕ Fin n) → φ.range := fun v => ⟨WeylAlgebra.of L v, hgen v⟩
  let lift : WeylAlgebra L (Fin n) →ₐ[L] φ.range :=
    weylLift g
      (fun i j => Subtype.ext (WeylAlgebra.of_inl_mul_comm L i j))
      (fun i j => Subtype.ext (WeylAlgebra.of_inr_mul_comm L i j))
      (fun hij => Subtype.ext (WeylAlgebra.of_inl_mul_of_inr_of_ne L hij))
      (fun i => Subtype.ext (WeylAlgebra.of_inl_mul_of_inr_self L i))
  have hcomp : φ.range.val.comp lift = AlgHom.id L (WeylAlgebra L (Fin n)) := by
    apply weyl_algHom_ext
    intro v
    change (lift (WeylAlgebra.of L v) : WeylAlgebra L (Fin n)) = WeylAlgebra.of L v
    rw [weylLift_of]
  intro a
  have ha : (lift a : WeylAlgebra L (Fin n)) = a := congrArg (fun f => f a) hcomp
  rw [← ha]
  exact (lift a).2

/-- Dual witness for non-membership in a subspace of a finite-dimensional coordinate space `ι → K`. -/
lemma exists_annihilating_vec {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule K (ι → K)) (b : ι → K) (hb : b ∉ W) :
    ∃ w : ι → K, (∀ y ∈ W, ∑ ν : ι, w ν * y ν = 0) ∧ ∑ ν : ι, w ν * b ν ≠ 0 := by
  let Q := (ι → K) ⧸ W
  let q₀ : Q := Submodule.Quotient.mk b
  have hq₀ : q₀ ≠ 0 := fun h0 => hb ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let B_Q := Module.Basis.ofVectorSpace K Q
  have hex_j : ∃ j, B_Q.repr q₀ j ≠ 0 := by
    by_contra hall; push Not at hall
    have hr0 : B_Q.repr q₀ = 0 := Finsupp.ext hall
    exact hq₀ (B_Q.repr.injective (hr0.trans (LinearEquiv.map_zero B_Q.repr).symm))
  obtain ⟨j, hj⟩ := hex_j
  let ℓ : (ι → K) →ₗ[K] K := (B_Q.coord j).comp W.mkQ
  have hℓW : ∀ y ∈ W, ℓ y = 0 := fun y hy => by
    change B_Q.coord j (Submodule.Quotient.mk y) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]
  let w : ι → K := fun ν => ℓ (Pi.single ν 1)
  have hℓ_eval : ∀ y : ι → K, ℓ y = ∑ ν : ι, w ν * y ν := by
    intro y
    have hy : y = ∑ ν : ι, y ν • Pi.single ν (1 : K) := by
      funext ν
      rw [Finset.sum_apply, Finset.sum_eq_single ν]
      · simp
      · intro τ _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_univ ν) hnot
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, fun y hy => ?_, ?_⟩
  · rw [← hℓ_eval y]; exact hℓW y hy
  · rw [← hℓ_eval b]; exact hj

/-- Linear-algebra surjectivity lift: if modulo every prime in a set `S_bij ∈ U` the generator
`of (k i) v` has a preimage of Weyl degree `≤ D`, and `U` avoids vanishing of every nonzero `c ∈ R`,
then `of L v ∈ Set.range φ`. -/
lemma exists_preimage_of_mod_p_bounded {L : Type} [Field L] [CharZero L]
    (S₀ : Finset L) {n : ℕ}
    (φ : WeylAlgebra L (Fin n) →ₐ[L] WeylAlgebra L (Fin n))
    (φR : WeylAlgebra (Algebra.adjoin ℤ (S₀ : Set L)) (Fin n) →ₐ[Algebra.adjoin ℤ (S₀ : Set L)]
      WeylAlgebra (Algebra.adjoin ℤ (S₀ : Set L)) (Fin n))
    (hφ_eq : weylBaseChange (Algebra.adjoin ℤ (S₀ : Set L)).val.toRingHom φR = φ)
    (D₀ D : ℕ)
    (hD₀ : ∀ v, weylDeg (φR (WeylAlgebra.of _ v)) ≤ D₀)
    {I : Type} {k : I → Type} [∀ i, Field (k i)]
    (πR : ∀ i : I, Algebra.adjoin ℤ (S₀ : Set L) →+* k i)
    (U : Ultrafilter I)
    (hU_ne : ∀ c : Algebra.adjoin ℤ (S₀ : Set L), c ≠ 0 → { i : I | πR i c ≠ 0 } ∈ U)
    (S_bij : Set I) (hS_bij : S_bij ∈ U)
    (hpre : ∀ i ∈ S_bij, ∀ v : Fin n ⊕ Fin n,
      ∃ u : WeylAlgebra (k i) (Fin n),
        weylBaseChange (πR i) φR u = WeylAlgebra.of (k i) v ∧ weylDeg u ≤ D)
    (v : Fin n ⊕ Fin n) :
    WeylAlgebra.of L v ∈ Set.range φ := by
  classical
  let R := Algebra.adjoin ℤ (S₀ : Set L)
  let D' : ℕ := max 1 (D * D₀)
  let M_D := monosUpTo n D
  let M' := monosUpTo n D'
  have hdeg_im : ∀ μ : M_D, weylDeg (φR (pbwMonomial R μ.1)) ≤ D' := fun μ =>
    le_trans (weylDeg_end_pbwMonomial_le φR hD₀ μ.1)
      (le_trans (Nat.mul_le_mul_right D₀ (mem_monosUpTo_iff.mp μ.2)) (le_max_right 1 _))
  have hdeg_v : weylDeg (WeylAlgebra.of R v) ≤ D' := by
    have h1 : weylDeg (WeylAlgebra.of R v) ≤ 1 := by
      unfold weylDeg
      have hx : pbwEquiv R (WeylAlgebra.of R v) = X v := by
        have := pbwEquiv_pbwMonomial R (Finsupp.single v 1)
        have hmon : pbwMonomial R (Finsupp.single v 1) = WeylAlgebra.of R v := by
          rcases v with i | i
          · unfold pbwMonomial monoProd
            have h0 : (fun j : Fin n => (Finsupp.single (Sum.inl i : Fin n ⊕ Fin n) 1) (Sum.inr j)) =
                fun _ => 0 := by funext j; simp
            have h1 : (fun j : Fin n => (Finsupp.single (Sum.inl i : Fin n ⊕ Fin n) 1) (Sum.inl j)) =
                fun j => if j = i then 1 else 0 := by
              funext j; by_cases hij : j = i <;> simp [hij]
            rw [h0, h1, listMonoProd_zero, one_mul,
              listMonoProd_single _ (List.nodup_finRange n) _ i (List.mem_finRange i) 1, pow_one]
          · unfold pbwMonomial monoProd
            have h0 : (fun j : Fin n => (Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) 1) (Sum.inl j)) =
                fun _ => 0 := by funext j; simp
            have h1 : (fun j : Fin n => (Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) 1) (Sum.inr j)) =
                fun j => if j = i then 1 else 0 := by
              funext j; by_cases hij : j = i <;> simp [hij]
            rw [h0, h1, listMonoProd_zero, mul_one,
              listMonoProd_single _ (List.nodup_finRange n) _ i (List.mem_finRange i) 1, pow_one]
        rw [hmon] at this
        simpa [X] using this
      rw [hx]
      exact totalDegree_X_le_one v
    exact le_trans h1 (le_max_left 1 _)
  let A : Matrix M' M_D R := fun ν μ => coeff ν.1 (pbwEquiv R (φR (pbwMonomial R μ.1)))
  let b : M' → R := fun ν => coeff ν.1 (pbwEquiv R (WeylAlgebra.of R v))
  have hlin_iff : ∀ {E : Type} [Field E] (ρ : R →+* E) (x : M_D → E),
      weylBaseChange ρ φR (∑ μ : M_D, x μ • pbwMonomial E μ.1) = WeylAlgebra.of E v ↔
      (A.map ρ).mulVec x = fun ν => ρ (b ν) := by
    intro E _ ρ x
    have hlhs_pbw : pbwEquiv E (weylBaseChange ρ φR (∑ μ : M_D, x μ • pbwMonomial E μ.1)) =
        ∑ μ : M_D, x μ • MvPolynomial.map ρ (pbwEquiv R (φR (pbwMonomial R μ.1))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, map_smul, ← weylMap_pbwMonomial ρ, ← weylMap_end, pbwEquiv_weylMap]
    have hrhs_pbw : pbwEquiv E (WeylAlgebra.of E v) =
        MvPolynomial.map ρ (pbwEquiv R (WeylAlgebra.of R v)) := by
      rw [← weylMap_of ρ, pbwEquiv_weylMap]
    constructor
    · intro hEq
      funext ν
      have hc := congrArg (fun a => coeff ν.1 (pbwEquiv E a)) hEq
      rw [hlhs_pbw, hrhs_pbw, coeff_sum, coeff_map] at hc
      rw [Matrix.mulVec, dotProduct]
      rw [← hc]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [coeff_smul, smul_eq_mul, coeff_map, Matrix.map_apply, mul_comm]
    · intro hmv
      apply (pbwEquiv E).injective
      rw [hlhs_pbw, hrhs_pbw]
      ext ν
      rw [coeff_sum, coeff_map]
      by_cases hν : ν ∈ M'
      · have hν_eq := congrFun hmv ⟨ν, hν⟩
        rw [Matrix.mulVec, dotProduct] at hν_eq
        rw [← hν_eq]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [coeff_smul, smul_eq_mul, coeff_map, Matrix.map_apply, mul_comm]
      · rw [coeff_eq_zero_of_notMem_monosUpTo hdeg_v hν, map_zero]
        refine Finset.sum_eq_zero fun μ _ => ?_
        rw [coeff_smul, coeff_map, coeff_eq_zero_of_notMem_monosUpTo (hdeg_im μ) hν, map_zero, smul_zero]
  let K_frac := FractionRing R
  let embL : K_frac →+* L := IsFractionRing.lift (g := R.val.toRingHom) Subtype.val_injective
  let A_K : Matrix M' M_D K_frac := A.map (algebraMap R K_frac)
  let b_K : M' → K_frac := fun ν => algebraMap R K_frac (b ν)
  let W : Submodule K_frac (M' → K_frac) := LinearMap.range (Matrix.mulVecLin A_K)
  by_cases hbW : b_K ∈ W
  · obtain ⟨x, hx⟩ := hbW
    let xL : M_D → L := fun μ => embL (x μ)
    have hemb_alg : ∀ r : R, embL (algebraMap R K_frac r) = R.val.toRingHom r :=
      fun r => IsFractionRing.lift_algebraMap Subtype.val_injective r
    have hxL : (A.map R.val.toRingHom).mulVec xL = fun ν => R.val.toRingHom (b ν) := by
      funext ν
      have hν := congrArg embL (congrFun hx ν)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_mul,
        Matrix.map_apply, A_K, b_K, hemb_alg] at hν ⊢
      exact hν
    have hu := (hlin_iff R.val.toRingHom xL).mpr hxL
    rw [hφ_eq] at hu
    exact ⟨∑ μ : M_D, xL μ • pbwMonomial L μ.1, hu⟩
  · exfalso
    obtain ⟨w_K, hwW, hwb⟩ := exists_annihilating_vec W b_K hbW
    have hwA : ∀ μ : M_D, ∑ ν : M', w_K ν * A_K ν μ = 0 := by
      intro μ
      have hmem : A_K.mulVec (Pi.single μ 1) ∈ W := ⟨Pi.single μ 1, rfl⟩
      have h0 := hwW _ hmem
      rw [← h0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      congr 1
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single μ]
      · simp
      · intro τ _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ μ) hnot
    -- Clear denominators of `w_K : M' → FractionRing R` into `R`.
    have hfrac : ∀ ν : M', ∃ (num : R) (den : nonZeroDivisors R),
        w_K ν = IsLocalization.mk' K_frac num den := fun ν => by
      obtain ⟨⟨num, den⟩, hEq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (w_K ν)
      exact ⟨num, den, hEq.symm⟩
    choose num den hw_mk using hfrac
    let d : R := ∏ ν : M', (den ν : R)
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => nonZeroDivisors.ne_zero (den ν).2
    let w_R : M' → R := fun ν => num ν * ∏ ν' ∈ Finset.univ.erase ν, (den ν' : R)
    have hwR_eq : ∀ ν : M', algebraMap R K_frac (w_R ν) = algebraMap R K_frac d * w_K ν := by
      intro ν
      have hden_ne : algebraMap R K_frac (den ν : R) ≠ 0 := by
        have h1 := (IsFractionRing.injective R K_frac).ne (nonZeroDivisors.ne_zero (den ν).2)
        rw [map_zero] at h1; exact h1
      apply mul_right_cancel₀ hden_ne
      have hd_split : (den ν : R) * (∏ ν' ∈ Finset.univ.erase ν, (den ν' : R)) = d :=
        Finset.mul_prod_erase Finset.univ (fun ν' => (den ν' : R)) (Finset.mem_univ ν)
      have hmk_spec : w_K ν * algebraMap R K_frac (den ν : R) = algebraMap R K_frac (num ν) := by
        rw [hw_mk ν, mul_comm]
        exact IsLocalization.mk'_spec' K_frac (num ν) (den ν)
      rw [mul_assoc, hmk_spec, ← map_mul, ← map_mul]
      congr 1
      calc w_R ν * (den ν : R)
          = num ν * ((den ν : R) * ∏ ν' ∈ Finset.univ.erase ν, (den ν' : R)) := by dsimp [w_R]; ring
        _ = d * num ν := by rw [hd_split, mul_comm]
    have hwR_A : ∀ μ : M_D, ∑ ν : M', w_R ν * A ν μ = 0 := by
      intro μ
      apply IsFractionRing.injective R K_frac
      rw [map_zero, map_sum]
      have h1 : ∑ ν : M', algebraMap R K_frac (w_R ν * A ν μ) =
          algebraMap R K_frac d * ∑ ν : M', w_K ν * A_K ν μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [map_mul, hwR_eq ν, mul_assoc]; rfl
      rw [h1, hwA μ, mul_zero]
    let c : R := ∑ ν : M', w_R ν * b ν
    have hc_ne : c ≠ 0 := by
      intro h0
      have hK := congrArg (algebraMap R K_frac) h0
      rw [map_zero, map_sum] at hK
      have h1 : ∑ ν : M', algebraMap R K_frac (w_R ν * b ν) =
          algebraMap R K_frac d * ∑ ν : M', w_K ν * b_K ν := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [map_mul, hwR_eq ν, mul_assoc]
      rw [h1] at hK
      have hdK : algebraMap R K_frac d ≠ 0 := by
        have h1 := (IsFractionRing.injective R K_frac).ne hd_ne
        rw [map_zero] at h1; exact h1
      exact hwb ((mul_eq_zero.mp hK).resolve_left hdK)
    -- Pick a good prime index `i ∈ S_bij` where `πR i c ≠ 0`.
    have hinter : (S_bij ∩ { i : I | πR i c ≠ 0 }) ∈ U :=
      Filter.inter_mem hS_bij (hU_ne c hc_ne)
    obtain ⟨i, hi_bij, hi_c⟩ := Filter.nonempty_of_mem hinter
    obtain ⟨u, hu_eq, hu_deg⟩ := hpre i hi_bij v
    let x : M_D → k i := fun μ => coeff μ.1 (pbwEquiv (k i) u)
    have hu_sum : u = ∑ μ : M_D, x μ • pbwMonomial (k i) μ.1 := by
      have h1 := (pbwEquiv (k i)).symm_apply_apply u
      rw [← h1]
      conv_lhs => rw [eq_sum_monosUpTo hu_deg, map_sum]
      rw [← Finset.sum_coe_sort M_D]
      refine Finset.sum_congr rfl fun μ _ => pbwEquiv_symm_monomial (k i) μ.1 _
    rw [hu_sum] at hu_eq
    have hmv := (hlin_iff (πR i) x).mp hu_eq
    have hc_zero : πR i c = 0 := by
      calc πR i c
          = ∑ ν : M', πR i (w_R ν) * πR i (b ν) := by simp [c, map_sum, map_mul]
        _ = ∑ ν : M', πR i (w_R ν) * ((A.map (πR i)).mulVec x ν) := by
            refine Finset.sum_congr rfl fun ν _ => by rw [congrFun hmv ν]
        _ = ∑ ν : M', ∑ μ : M_D, πR i (w_R ν) * (πR i (A ν μ) * x μ) := by
            refine Finset.sum_congr rfl fun ν _ => by
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              rfl
        _ = ∑ μ : M_D, (∑ ν : M', πR i (w_R ν) * πR i (A ν μ)) * x μ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ν _ => by ring
        _ = ∑ μ : M_D, πR i (∑ ν : M', w_R ν * A ν μ) * x μ := by
            refine Finset.sum_congr rfl fun μ _ => by simp [map_sum, map_mul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun μ _ => by rw [hwR_A μ, map_zero, zero_mul]
    exact hi_c hc_zero

/- ### Section 8D: GoodSpec Wrapper, Spreading Out, and Main Theorem -/

/-- Bundled witness of a good mod-`p` specialization of `R = ℤ[S₀]` for a given `(c, B)`. -/
structure GoodSpec (R : Type) [CommRing R] (c : R) (B : ℕ) where
  p : ℕ
  hp : Fact p.Prime
  S : Type
  instS : CommRing S
  f : R →+* S
  ι : Type
  instFintype : Fintype ι
  F : ι → Type
  instF : ∀ j, Field (F j)
  instCharP : ∀ j, CharP (F j) p
  π : ∀ j, S →+* F j
  j₀ : ι
  hB : B < p
  hp_nzd : ∀ s : S, (p : S) * s = 0 → s = 0
  hker : ∀ s : S, (∀ j, π j s = 0) → ∃ t : S, s = (p : S) * t
  hc_ne : π j₀ (f c) ≠ 0

lemma exists_goodSpec {L : Type} [Field L] [CharZero L]
    (S₀ : Finset L) (c : Algebra.adjoin ℤ (S₀ : Set L)) (hc : c ≠ 0) (B : ℕ) :
    Nonempty (GoodSpec (Algebra.adjoin ℤ (S₀ : Set L)) c B) := by
  obtain ⟨p, hp, S, instS, f, ι, instFin, F, instF, instCharP, π, j₀, hB, hp_nzd, hker, hc_ne⟩ :=
    exists_good_specialization S₀ c hc B
  exact ⟨⟨p, hp, S, instS, f, ι, instFin, F, instF, instCharP, π, j₀, hB, hp_nzd, hker, hc_ne⟩⟩

/-- Spread an endomorphism `φ` of `WeylAlgebra L (Fin n)` out to a finitely generated
`ℤ`-subalgebra `R = ℤ[S₀] ⊆ L`. -/
lemma exists_spread_out {L : Type} [Field L] {n : ℕ}
    (φ : WeylAlgebra L (Fin n) →ₐ[L] WeylAlgebra L (Fin n)) :
    ∃ (S₀ : Finset L)
      (φR : WeylAlgebra (Algebra.adjoin ℤ (S₀ : Set L)) (Fin n) →ₐ[Algebra.adjoin ℤ (S₀ : Set L)]
        WeylAlgebra (Algebra.adjoin ℤ (S₀ : Set L)) (Fin n)),
      weylBaseChange (Algebra.adjoin ℤ (S₀ : Set L)).val.toRingHom φR = φ := by
  classical
  let S₀ : Finset L :=
    (Finset.univ : Finset (Fin n ⊕ Fin n)).biUnion fun v =>
      (pbwEquiv L (φ (WeylAlgebra.of L v))).support.image
        (fun μ => coeff μ (pbwEquiv L (φ (WeylAlgebra.of L v))))
  let R := Algebra.adjoin ℤ (S₀ : Set L)
  have hcoeff_mem : ∀ v μ, μ ∈ (pbwEquiv L (φ (WeylAlgebra.of L v))).support →
      coeff μ (pbwEquiv L (φ (WeylAlgebra.of L v))) ∈ R := fun v μ hμ =>
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨v, Finset.mem_univ v, Finset.mem_image_of_mem _ hμ⟩))
  let p_v : (Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) R := fun v =>
    ∑ μ ∈ (pbwEquiv L (φ (WeylAlgebra.of L v))).support,
      monomial μ (⟨coeff μ (pbwEquiv L (φ (WeylAlgebra.of L v))),
        if h : μ ∈ (pbwEquiv L (φ (WeylAlgebra.of L v))).support then hcoeff_mem v μ h
        else by rw [MvPolynomial.notMem_support_iff.mp h]; exact R.zero_mem⟩ : R)
  let gen_R : (Fin n ⊕ Fin n) → WeylAlgebra R (Fin n) := fun v => (pbwEquiv R).symm (p_v v)
  have hgen_map : ∀ v, weylMap R.val.toRingHom (gen_R v) = φ (WeylAlgebra.of L v) := by
    intro v
    apply (pbwEquiv L).injective
    rw [pbwEquiv_weylMap, show pbwEquiv R (gen_R v) = p_v v from (pbwEquiv R).apply_symm_apply _]
    simp only [p_v, map_sum]
    conv_rhs => rw [(pbwEquiv L (φ (WeylAlgebra.of L v))).as_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_monomial]
    rfl
  have hinj : Function.Injective (weylMap R.val.toRingHom (n := n)) :=
    weylMap_injective (g := R.val.toRingHom) Subtype.val_injective
  let φR : WeylAlgebra R (Fin n) →ₐ[R] WeylAlgebra R (Fin n) :=
    weylLift gen_R
      (fun i j => hinj (by
        rw [map_mul, map_mul, hgen_map, hgen_map, ← map_mul, ← map_mul, WeylAlgebra.of_inl_mul_comm]))
      (fun i j => hinj (by
        rw [map_mul, map_mul, hgen_map, hgen_map, ← map_mul, ← map_mul, WeylAlgebra.of_inr_mul_comm]))
      (fun hij => hinj (by
        rw [map_mul, map_mul, hgen_map, hgen_map, ← map_mul, ← map_mul,
          WeylAlgebra.of_inl_mul_of_inr_of_ne L hij]))
      (fun i => hinj (by
        rw [map_mul, map_add, map_mul, map_one, hgen_map, hgen_map, ← map_mul, ← map_mul,
          ← map_one φ, ← map_add, WeylAlgebra.of_inl_mul_of_inr_self]))
  refine ⟨S₀, φR, ?_⟩
  apply weyl_algHom_ext
  intro v
  rw [weylBaseChange, weylLift_of]
  change weylMap R.val.toRingHom (weylLift gen_R _ _ _ _ (WeylAlgebra.of R v)) = φ (WeylAlgebra.of L v)
  rw [weylLift_of]
  exact hgen_map v

/-- Ultraproduct gluing step: given a family of characteristic-`p i` Weyl endomorphisms `φ_i`
whose center maps `centerEnd (φ_i i)` are uniformly degree-bounded Poisson endomorphisms, apply the
Poisson Conjecture over the characteristic-zero ultraproduct field `UltraField k U` to obtain a
uniform degree bound `D` on preimages of generators on a set `S_bij ∈ U`. -/
lemma exists_uniform_deg_bound_of_poisson {n : ℕ}
    (h : ∀ (K : Type) [Field K] [CharZero K], Arxiv.«math.0608009».PoissonConjectureFor K n)
    {I : Type} (k : I → Type) [∀ i, Field (k i)]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, CharP (k i) (p i)]
    (U : Ultrafilter I) (hU_p : ∀ B : ℕ, { i : I | B < p i } ∈ U)
    (D₀ : ℕ)
    (φ_i : ∀ i : I, WeylAlgebra (k i) (Fin n) →ₐ[k i] WeylAlgebra (k i) (Fin n))
    (hψ_deg : ∀ i v, (centerEnd (φ_i i) (X v)).totalDegree ≤ D₀)
    (hψ_pois : ∀ i, Arxiv.«math.0608009».IsPoissonEndomorphism (centerEnd (φ_i i))) :
    ∃ (D : ℕ) (S_bij : Set I), S_bij ∈ U ∧
      ∀ i ∈ S_bij, ∀ v : Fin n ⊕ Fin n,
        ∃ u : WeylAlgebra (k i) (Fin n), φ_i i u = WeylAlgebra.of (k i) v ∧ weylDeg u ≤ D := by
  classical
  let ψ_i : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i) →ₐ[k i] MvPolynomial (Fin n ⊕ Fin n) (k i) :=
    fun i => centerEnd (φ_i i)
  let K : Type := UltraField k U
  have : CharZero K := ultraField_charZero p hU_p
  let ψ_K : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin n) K :=
    MvPolynomial.aeval (fun v => glue U D₀ (fun i => ψ_i i (X v)))
  have hψK_pois : Arxiv.«math.0608009».IsPoissonEndomorphism ψ_K := by
    intro v w
    simp only [ψ_K, aeval_X]
    rw [glue_poissonBracket U (fun i => hψ_deg i v) (fun i => hψ_deg i w)]
    have hbr_eq : (fun i => poissonBracket (ψ_i i (X v)) (ψ_i i (X w))) =
        (fun i => poissonBracket (X v : MvPolynomial (Fin n ⊕ Fin n) (k i)) (X w)) :=
      funext fun i => hψ_pois i v w
    rw [hbr_eq]
    have hglue0 : glue U (D₀ + D₀) (fun i : I => (0 : MvPolynomial (Fin n ⊕ Fin n) (k i))) = 0 := by
      have h0 := glue_C U (n := n) (D := D₀ + D₀) (0 : ∀ i : I, k i)
      rw [map_zero, map_zero] at h0
      exact (congrArg (glue U (D₀ + D₀)) (funext fun i => (map_zero C).symm)).trans h0
    have hglue1 : glue U (D₀ + D₀) (fun i : I => (1 : MvPolynomial (Fin n ⊕ Fin n) (k i))) = 1 := by
      have h1 := glue_C U (n := n) (D := D₀ + D₀) (1 : ∀ i : I, k i)
      rw [map_one, map_one] at h1
      exact (congrArg (glue U (D₀ + D₀)) (funext fun i => (map_one C).symm)).trans h1
    have hgluem1 : glue U (D₀ + D₀) (fun i : I => (-1 : MvPolynomial (Fin n ⊕ Fin n) (k i))) = -1 := by
      have hm1 := glue_C U (n := n) (D := D₀ + D₀) (-1 : ∀ i : I, k i)
      rw [map_neg, map_one, map_neg, map_one] at hm1
      have hfun : (fun i : I => (-1 : MvPolynomial (Fin n ⊕ Fin n) (k i))) =
          (fun i : I => C ((-1 : ∀ j : I, k j) i)) := by
        funext i; change -1 = C (-1); rw [map_neg, map_one]
      rw [hfun]; exact hm1
    rcases v with a | a <;> rcases w with b | b
    · simp only [poissonBracket_X_inl_inl]; exact hglue0
    · simp only [poissonBracket_X_inl_inr]
      split_ifs
      · exact hglue1
      · exact hglue0
    · simp only [poissonBracket_X_inr_inl]
      split_ifs
      · exact hgluem1
      · exact hglue0
    · simp only [poissonBracket_X_inr_inr]; exact hglue0
  have hψK_bij : Function.Bijective ψ_K := h K ψ_K hψK_pois
  let χ_K : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin n) K :=
    (AlgEquiv.ofBijective ψ_K hψK_bij).symm.toAlgHom
  have hψχ_K : ∀ v, ψ_K (χ_K (X v)) = X v := fun v =>
    (AlgEquiv.ofBijective ψ_K hψK_bij).apply_symm_apply (X v)
  have hχψ_K : ∀ v, χ_K (ψ_K (X v)) = X v := fun v =>
    (AlgEquiv.ofBijective ψ_K hψK_bij).symm_apply_apply (X v)
  let D : ℕ := max 1 (Finset.univ.sup (fun v : Fin n ⊕ Fin n => (χ_K (X v)).totalDegree))
  have hD_le : ∀ v, (χ_K (X v)).totalDegree ≤ D := fun v =>
    le_trans (Finset.le_sup (f := fun v : Fin n ⊕ Fin n => (χ_K (X v)).totalDegree) (Finset.mem_univ v))
      (le_max_right 1 _)
  have hlift_coeff : ∀ (v : Fin n ⊕ Fin n) (μ : (Fin n ⊕ Fin n) →₀ ℕ),
      ∃ f : ∀ i : I, k i, Ideal.Quotient.mk (ultraIdeal k U) f = coeff μ (χ_K (X v)) :=
    fun v μ => Ideal.Quotient.mk_surjective _
  choose cχ hcχ using hlift_coeff
  let χ_gen : ∀ i : I, (Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) (k i) :=
    fun i v => ∑ μ ∈ monosUpTo n D, monomial μ (cχ v μ i)
  let χ_i : ∀ i : I, MvPolynomial (Fin n ⊕ Fin n) (k i) →ₐ[k i] MvPolynomial (Fin n ⊕ Fin n) (k i) :=
    fun i => MvPolynomial.aeval (χ_gen i)
  have hχi_deg : ∀ i v, (χ_i i (X v)).totalDegree ≤ D := fun i v => by
    simp only [χ_i, aeval_X, χ_gen]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun μ hμ => ?_)
    exact le_trans (totalDegree_monomial_le μ (cχ v μ i)) (mem_monosUpTo_iff.mp hμ)
  have hχi_glue : ∀ v, glue U D (fun i => χ_i i (X v)) = χ_K (X v) := fun v => by
    ext μ
    rw [coeff_glue_of_deg U (fun i => hχi_deg i v)]
    by_cases hμ : μ ∈ monosUpTo n D
    · have hcoeff : (fun i => coeff μ (χ_i i (X v))) = cχ v μ := by
        funext i
        simp only [χ_i, aeval_X, χ_gen, coeff_sum, coeff_monomial]
        rw [Finset.sum_eq_single μ]
        · simp
        · intro τ _ hne; exact if_neg hne
        · intro hnot; exact absurd hμ hnot
      rw [hcoeff, hcχ v μ]
    · rw [coeff_eq_zero_of_notMem_monosUpTo (hD_le v) hμ]
      have hcoeff0 : (fun i => coeff μ (χ_i i (X v))) = 0 := by
        funext i
        exact coeff_eq_zero_of_notMem_monosUpTo (hχi_deg i v) hμ
      rw [hcoeff0, map_zero]
  let D_comp : ℕ := max 1 (max (D * D₀) (D₀ * D))
  have hψχ_ev : ∀ v, { i : I | ψ_i i (χ_i i (X v)) = X v } ∈ U := by
    intro v
    have hdeg1 : ∀ i, (ψ_i i (χ_i i (X v))).totalDegree ≤ D_comp := fun i => by
      have hae : ψ_i i (χ_i i (X v)) = MvPolynomial.aeval (fun w => ψ_i i (X w)) (χ_i i (X v)) := by
        have hEq : ψ_i i = MvPolynomial.aeval (fun w => ψ_i i (X w)) := by
          apply MvPolynomial.algHom_ext; intro w; simp
        exact congrArg (fun f => f (χ_i i (X v))) hEq
      rw [hae]
      exact le_trans (totalDegree_aeval_le _ (hψ_deg i) _)
        (le_trans (Nat.mul_le_mul_right D₀ (hχi_deg i v))
          (le_trans (le_max_left _ _) (le_max_right 1 _)))
    have hdeg2 : ∀ i, (X v : MvPolynomial (Fin n ⊕ Fin n) (k i)).totalDegree ≤ D_comp := fun i =>
      le_trans (totalDegree_X_le_one v) (le_max_left 1 _)
    rw [← glue_eq_iff_eventually U hdeg1 hdeg2]
    have hdeg_mid : ∀ i, (MvPolynomial.aeval (fun w => ψ_i i (X w)) (χ_i i (X v))).totalDegree ≤ D * D₀ :=
      fun i => le_trans (totalDegree_aeval_le _ (hψ_deg i) _) (Nat.mul_le_mul_right D₀ (hχi_deg i v))
    have hglue1 : glue U D_comp (fun i => ψ_i i (χ_i i (X v))) =
        glue U (D * D₀) (fun i => MvPolynomial.aeval (fun w => ψ_i i (X w)) (χ_i i (X v))) := by
      have hfun : (fun i => ψ_i i (χ_i i (X v))) =
          (fun i => MvPolynomial.aeval (fun w => ψ_i i (X w)) (χ_i i (X v))) := by
        funext i
        have hEq : ψ_i i = MvPolynomial.aeval (fun w => ψ_i i (X w)) := by
          apply MvPolynomial.algHom_ext; intro w; simp
        exact congrArg (fun f => f (χ_i i (X v))) hEq
      rw [hfun]
      exact glue_eq_of_deg U (fun i => by rw [← congrFun hfun i]; exact hdeg1 i) hdeg_mid
    rw [hglue1, ← glue_aeval U (fun i w => ψ_i i (X w)) hψ_deg (fun i => χ_i i (X v)) (fun i => hχi_deg i v),
      hχi_glue v, glue_X U (le_max_left 1 _) v]
    exact hψχ_K v
  have hχψ_ev : ∀ v, { i : I | χ_i i (ψ_i i (X v)) = X v } ∈ U := by
    intro v
    have hdeg1 : ∀ i, (χ_i i (ψ_i i (X v))).totalDegree ≤ D_comp := fun i => by
      have hae : χ_i i (ψ_i i (X v)) = MvPolynomial.aeval (fun w => χ_i i (X w)) (ψ_i i (X v)) := by
        have hEq : χ_i i = MvPolynomial.aeval (fun w => χ_i i (X w)) := by
          apply MvPolynomial.algHom_ext; intro w; simp
        exact congrArg (fun f => f (ψ_i i (X v))) hEq
      rw [hae]
      exact le_trans (totalDegree_aeval_le _ (hχi_deg i) _)
        (le_trans (Nat.mul_le_mul_right D (hψ_deg i v))
          (le_trans (le_max_right _ _) (le_max_right 1 _)))
    have hdeg2 : ∀ i, (X v : MvPolynomial (Fin n ⊕ Fin n) (k i)).totalDegree ≤ D_comp := fun i =>
      le_trans (totalDegree_X_le_one v) (le_max_left 1 _)
    rw [← glue_eq_iff_eventually U hdeg1 hdeg2]
    have hdeg_mid : ∀ i, (MvPolynomial.aeval (fun w => χ_i i (X w)) (ψ_i i (X v))).totalDegree ≤ D₀ * D :=
      fun i => le_trans (totalDegree_aeval_le _ (hχi_deg i) _) (Nat.mul_le_mul_right D (hψ_deg i v))
    have hglue1 : glue U D_comp (fun i => χ_i i (ψ_i i (X v))) =
        glue U (D₀ * D) (fun i => MvPolynomial.aeval (fun w => χ_i i (X w)) (ψ_i i (X v))) := by
      have hfun : (fun i => χ_i i (ψ_i i (X v))) =
          (fun i => MvPolynomial.aeval (fun w => χ_i i (X w)) (ψ_i i (X v))) := by
        funext i
        have hEq : χ_i i = MvPolynomial.aeval (fun w => χ_i i (X w)) := by
          apply MvPolynomial.algHom_ext; intro w; simp
        exact congrArg (fun f => f (ψ_i i (X v))) hEq
      rw [hfun]
      exact glue_eq_of_deg U (fun i => by rw [← congrFun hfun i]; exact hdeg1 i) hdeg_mid
    rw [hglue1, ← glue_aeval U (fun i w => χ_i i (X w)) hχi_deg (fun i => ψ_i i (X v)) (fun i => hψ_deg i v),
      glue_X U (le_max_left 1 _) v]
    have hχK_eq : MvPolynomial.aeval (fun w => glue U D (fun i => χ_i i (X w))) = χ_K := by
      apply MvPolynomial.algHom_ext
      intro w
      rw [aeval_X, hχi_glue w]
    rw [hχK_eq]
    have hψK_v : ψ_K (X v) = glue U D₀ (fun i => ψ_i i (X v)) := by simp [ψ_K]
    rw [← hψK_v]
    exact hχψ_K v
  let S_bij : Set I :=
    (⋂ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), { i : I | ψ_i i (χ_i i (X v)) = X v }) ∩
    (⋂ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), { i : I | χ_i i (ψ_i i (X v)) = X v })
  have hS_bij : S_bij ∈ U :=
    Filter.inter_mem
      ((Filter.biInter_finset_mem _).mpr fun v _ => hψχ_ev v)
      ((Filter.biInter_finset_mem _).mpr fun v _ => hχψ_ev v)
  refine ⟨D, S_bij, hS_bij, ?_⟩
  intro i hi v
  have hleft : ∀ w, χ_i i (centerEnd (φ_i i) (X w)) = X w := fun w =>
    Set.mem_iInter₂.mp hi.2 w (Finset.mem_univ w)
  have hright : ∀ w, centerEnd (φ_i i) (χ_i i (X w)) = X w := fun w =>
    Set.mem_iInter₂.mp hi.1 w (Finset.mem_univ w)
  obtain ⟨u, hu_eq, hu_deg⟩ :=
    weylDeg_preimage_le_of_centerEnd_inv (p := p i) (φ_i i) (χ_i i) hleft hright v
  exact ⟨u, hu_eq, le_trans hu_deg (hχi_deg i v)⟩

/-- Main theorem: if the Poisson Conjecture in dimension `n` holds over every characteristic-zero
field in `Type`, then the Dixmier Conjecture in dimension `n` holds over every characteristic-zero
field in `Type`. -/
theorem dixmier_of_poisson (n : ℕ)
    (h : ∀ (K : Type) [Field K] [CharZero K], Arxiv.«math.0608009».PoissonConjectureFor K n)
    (L : Type) [Field L] [CharZero L]
    (φ : WeylAlgebra L (Fin n) →ₐ[L] WeylAlgebra L (Fin n)) :
    Function.Bijective φ := by
  classical
  refine ⟨weyl_injective_charZero φ, ?_⟩
  apply weyl_surjective_of_of_mem_range φ
  obtain ⟨S₀, φR, hφ_eq⟩ := exists_spread_out φ
  let R := Algebra.adjoin ℤ (S₀ : Set L)
  let D₀ : ℕ := Finset.univ.sup (fun v : Fin n ⊕ Fin n => weylDeg (φR (WeylAlgebra.of R v)))
  have hD₀ : ∀ v : Fin n ⊕ Fin n, weylDeg (φR (WeylAlgebra.of R v)) ≤ D₀ :=
    fun v => Finset.le_sup (f := fun v : Fin n ⊕ Fin n => weylDeg (φR (WeylAlgebra.of R v))) (Finset.mem_univ v)
  let I : Type := { c : R // c ≠ 0 } × ℕ
  let gs : ∀ i : I, GoodSpec R i.1.1 i.2 := fun i =>
    Classical.choice (exists_goodSpec S₀ i.1.1 i.1.2 i.2)
  let p : I → ℕ := fun i => (gs i).p
  have : ∀ i : I, Fact (p i).Prime := fun i => (gs i).hp
  let k : I → Type := fun i => (gs i).F (gs i).j₀
  let _ : ∀ i : I, Field (k i) := fun i => (gs i).instF (gs i).j₀
  have : ∀ i : I, CharP (k i) (p i) := fun i => (gs i).instCharP (gs i).j₀
  let πR : ∀ i : I, R →+* k i := fun i => ((gs i).π (gs i).j₀).comp (gs i).f
  let φ_i : ∀ i : I, WeylAlgebra (k i) (Fin n) →ₐ[k i] WeylAlgebra (k i) (Fin n) :=
    fun i => weylBaseChange (πR i) φR
  have hψ_deg : ∀ i v, (centerEnd (φ_i i) (X v)).totalDegree ≤ D₀ := fun i v => by
    refine le_trans (centerEnd_totalDegree_X_le (φ_i i) v) ?_
    have h1 : φ_i i (WeylAlgebra.of (k i) v) = weylMap (πR i) (φR (WeylAlgebra.of R v)) := by
      simp [φ_i, weylBaseChange]
    rw [h1]
    exact le_trans (weylDeg_weylMap_le (πR i) _) (hD₀ v)
  have hψ_pois : ∀ i, Arxiv.«math.0608009».IsPoissonEndomorphism (centerEnd (φ_i i)) := fun i => by
    let _ : CommRing (gs i).S := (gs i).instS
    let _ : ∀ j, Field ((gs i).F j) := (gs i).instF
    have : ∀ j, CharP ((gs i).F j) (p i) := (gs i).instCharP
    have hcomp : φ_i i = weylBaseChange ((gs i).π (gs i).j₀) (weylBaseChange (gs i).f φR) :=
      weylBaseChange_comp (gs i).f ((gs i).π (gs i).j₀) φR
    rw [hcomp]
    exact centerEnd_isPoisson_of_lift (p i) (gs i).hp_nzd (weylBaseChange (gs i).f φR)
      (gs i).F (gs i).π (gs i).hker (gs i).j₀
  let 𝒢 : Set (Set I) :=
    (Set.range fun B : ℕ => { i : I | B < p i }) ∪
    (Set.range fun c : { c : R // c ≠ 0 } => { i : I | πR i c.1 ≠ 0 })
  have h𝒢_neBot : (Filter.generate 𝒢).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro s hs_sub hs_fin
    let sf : Finset (Set I) := hs_fin.toFinset
    let B_of : Set I → ℕ := fun T =>
      if hB : ∃ B : ℕ, T = { i : I | B < p i } then Classical.choose hB else 0
    let c_of : Set I → { c : R // c ≠ 0 } := fun T =>
      if hc : ∃ c : { c : R // c ≠ 0 }, T = { i : I | πR i c.1 ≠ 0 } then Classical.choose hc
      else ⟨1, one_ne_zero⟩
    let B_max : ℕ := sf.sup B_of
    let c_prod : R := ∏ T ∈ sf, (c_of T).1
    have hc_prod : c_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun T _ => (c_of T).2
    let i₀ : I := (⟨c_prod, hc_prod⟩, B_max)
    refine ⟨i₀, ?_⟩
    intro T hT
    have hTsf : T ∈ sf := hs_fin.mem_toFinset.mpr hT
    rcases hs_sub hT with ⟨B, hBT⟩ | ⟨c, hcT⟩
    · have hex : ∃ B : ℕ, T = { i : I | B < p i } := ⟨B, hBT.symm⟩
      have hT_eq : T = { i : I | B_of T < p i } := by
        simp only [B_of, dif_pos hex]
        exact Classical.choose_spec hex
      rw [hT_eq]
      exact lt_of_le_of_lt (Finset.le_sup (f := B_of) hTsf) (gs i₀).hB
    · have hex : ∃ c : { c : R // c ≠ 0 }, T = { i : I | πR i c.1 ≠ 0 } := ⟨c, hcT.symm⟩
      have hT_eq : T = { i : I | πR i (c_of T).1 ≠ 0 } := by
        simp only [c_of, dif_pos hex]
        exact Classical.choose_spec hex
      rw [hT_eq]
      change πR i₀ (c_of T).1 ≠ 0
      intro h0
      have hdvd : (c_of T).1 ∣ c_prod := Finset.dvd_prod_of_mem (fun X => (c_of X).1) hTsf
      obtain ⟨q, hq⟩ := hdvd
      have hc0 : πR i₀ c_prod = 0 := by rw [hq, map_mul, h0, zero_mul]
      exact (gs i₀).hc_ne hc0
  let U : Ultrafilter I := Ultrafilter.of (Filter.generate 𝒢)
  have hU_le : (U : Filter I) ≤ Filter.generate 𝒢 := Ultrafilter.of_le _
  have hU_p : ∀ B : ℕ, { i : I | B < p i } ∈ U := fun B =>
    hU_le (Filter.mem_generate_of_mem (Or.inl ⟨B, rfl⟩))
  have hU_ne : ∀ c : R, c ≠ 0 → { i : I | πR i c ≠ 0 } ∈ U := fun c hc =>
    hU_le (Filter.mem_generate_of_mem (Or.inr ⟨⟨c, hc⟩, rfl⟩))
  obtain ⟨D, S_bij, hS_bij, hpre⟩ :=
    exists_uniform_deg_bound_of_poisson h k p U hU_p D₀ φ_i hψ_deg hψ_pois
  exact exists_preimage_of_mod_p_bounded S₀ φ φR hφ_eq D₀ D hD₀ πR U hU_ne S_bij hS_bij hpre

end DixmierPoissonProof

theorem OMA.solution : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.poisson_implication := by
  intro n h L _ _ φ
  exact DixmierPoissonProof.dixmier_of_poisson n h L φ
