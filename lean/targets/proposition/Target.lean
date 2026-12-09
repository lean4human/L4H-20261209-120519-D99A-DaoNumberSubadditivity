import Mathlib

open IsLocalRing
open scoped BigOperators

inductive DaoNumberKind
  | mFull
  | full
  | weaklyFull

private theorem daoCotangentFinrank {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) :
    Module.finrank (ResidueField R) (CotangentSpace R) = 2 := by
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp ‹IsRegularLocalRing R›
  rw [hdim] at h
  exact_mod_cast h

noncomputable def daoCotangentCoordinates {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) :
    CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R) :=
  (Module.finBasisOfFinrankEq _ _ (daoCotangentFinrank hdim)).equivFun

/-- The property holds for every lift of a class in some nonempty basic Zariski open. -/
def daoForGeneral {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) (P : R → Prop) : Prop :=
  ∃ p : MvPolynomial (Fin 2) (ResidueField R), p ≠ 0 ∧
    ∀ x : maximalIdeal R,
      MvPolynomial.eval (daoCotangentCoordinates hdim ((maximalIdeal R).toCotangent x)) p ≠ 0 →
        P (x : R)

def daoFullness {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) (kind : DaoNumberKind) (J : Ideal R) : Prop :=
  match kind with
  | .mFull => daoForGeneral hdim fun x => (J * maximalIdeal R).colon ({x} : Set R) = J
  | .full => daoForGeneral hdim fun x => J.colon ({x} : Set R) = J.colon (maximalIdeal R : Set R)
  | .weaklyFull => (J * maximalIdeal R).colon (maximalIdeal R : Set R) = J

def daoThresholds {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) (kind : DaoNumberKind) (I : Ideal R) : Set ℕ :=
  {a | ∀ n ≥ a, daoFullness hdim kind (I * maximalIdeal R ^ n)}

/-- Miranda-Neto, Queiroz and Trajano, arXiv:2612.03737v1, Question 2.3. -/
def wishpool_target_prop : Prop :=
  ∀ (R : Type*) [CommRing R] [IsRegularLocalRing R] [Infinite (ResidueField R)],
    ∀ (hdim : ringKrullDim R = 2) (ι : Type*) (s : Finset ι),
      s.Nonempty → ∀ (I : ι → Ideal R),
        (∀ i ∈ s, (I i).radical = maximalIdeal R) →
        ∀ kind : DaoNumberKind,
          ∃ (d : ℕ) (a : {i // i ∈ s} → ℕ),
            IsLeast (daoThresholds hdim kind (∏ i ∈ s, I i)) d ∧
            (∀ i : {i // i ∈ s}, IsLeast (daoThresholds hdim kind (I i)) (a i)) ∧
            d ≤ ∑ i ∈ s.attach, a i
