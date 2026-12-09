-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Factorization.DaoSubadditivity.Question23

open IsLocalRing
open scoped BigOperators

private def upstreamDaoKind : DaoNumberKind → DaoSubadditivity.Kind
  | .mFull => .mFull
  | .full => .full
  | .weaklyFull => .weaklyFull

private theorem leastDaoNumber {R : Type*} [CommRing R] [IsRegularLocalRing R]
    [Infinite (ResidueField R)] (hdim : ringKrullDim R = 2) (kind : DaoNumberKind)
    (I : Ideal R) (hI : I.radical = maximalIdeal R) :
    IsLeast (daoThresholds hdim kind I)
      (DaoSubadditivity.daoNumber hdim (upstreamDaoKind kind) I hI) := by
  classical
  let P := DaoSubadditivity.property (DaoSubadditivity.cotangentCoordinates hdim)
    (upstreamDaoKind kind)
  have hLeast : IsLeast {a | DaoSubadditivity.Tail (maximalIdeal R) P I a}
      (DaoSubadditivity.daoNumber hdim (upstreamDaoKind kind) I hI) := by
    unfold DaoSubadditivity.daoNumber
    generalize_proofs
    have hTail : ∃ a, DaoSubadditivity.Tail (maximalIdeal R) P I a := by assumption
    exact ⟨Nat.find_spec hTail, fun _ ha => Nat.find_min' hTail ha⟩
  cases kind <;> exact hLeast

theorem wishpool_solution : wishpool_target_prop := by
  intro R _ _ _ hdim ι s hs I hI kind
  have hprod : (∏ i ∈ s, I i).radical = maximalIdeal R :=
    Finset.prod_induction_nonempty I (fun J => J.radical = maximalIdeal R)
      (fun _ _ ha hb => by rw [Ideal.radical_mul, ha, hb, inf_idem]) hs hI
  exact ⟨DaoSubadditivity.daoNumber hdim (upstreamDaoKind kind) _ hprod,
    fun i => DaoSubadditivity.daoNumber hdim (upstreamDaoKind kind) (I i) (hI i i.prop),
    leastDaoNumber hdim kind _ hprod,
    fun i => leastDaoNumber hdim kind (I i) (hI i i.prop),
    DaoSubadditivity.question23 hdim s hs I hI (upstreamDaoKind kind)⟩
