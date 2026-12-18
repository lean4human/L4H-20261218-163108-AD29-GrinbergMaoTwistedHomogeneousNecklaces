-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.GroupWords.TwistedNecklaces

open D5.S3.Combinatorics.GroupWords.TwistedNecklaces

universe u
variable {G : Type u} [Group G] {K : Set G} {m : ℕ}

/-- Repackage the target's standalone vertex data in the pinned upstream type. -/
private def toUpstream (v : GrinbergMao.Vertex K m) : Vertex K m :=
  ⟨v.first, v.rest, v.length_rest, v.twist, v.twist_mem⟩

private def fromUpstream (v : Vertex K m) : GrinbergMao.Vertex K m :=
  ⟨v.first, v.rest, v.length_rest, v.twist, v.twist_mem⟩

/-- The two records preserve both generating moves literally. -/
private def twistedClassEquiv (closed : GrinbergMao.ConjClosed K) (m : ℕ) :
    GrinbergMao.TwistedClasses closed m ≃ TwistedClasses closed m where
  toFun := Quot.lift (fun v => Quot.mk (VertexStep closed) (toUpstream v)) (by
    intro v w step
    cases step with
    | left g v => exact Quot.sound (VertexStep.left g (toUpstream v))
    | shift v => exact Quot.sound (VertexStep.shift (toUpstream v)))
  invFun := Quot.lift (fun v => Quot.mk (GrinbergMao.VertexStep closed) (fromUpstream v)) (by
    intro v w step
    cases step with
    | left g v => exact Quot.sound (GrinbergMao.VertexStep.left g (fromUpstream v))
    | shift v => exact Quot.sound (GrinbergMao.VertexStep.shift (fromUpstream v)))
  left_inv := by
    intro c
    induction c using Quot.ind with
    | mk v => cases v <;> rfl
  right_inv := by
    intro c
    induction c using Quot.ind with
    | mk v => cases v <;> rfl

private theorem increments_agree (v : GrinbergMao.Vertex K m) :
    GrinbergMao.increments v = increments (toUpstream v) := by
  unfold GrinbergMao.increments increments
  dsimp only [toUpstream]
  generalize v.twist * v.first = terminal
  generalize v.first = first
  generalize v.rest = rest
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih =>
    exact congrArg (List.cons (first⁻¹ * next)) (ih next)

theorem wishpool_solution : wishpool_target_prop.{u} := by
  intro G groupG finiteG K closed m
  obtain ⟨e, he, _⟩ := result (K := K) closed m
  let f : GrinbergMao.TwistedClasses closed m ≃ GrinbergMao.CyclicClasses K m :=
    (twistedClassEquiv closed m).trans e
  refine ⟨f, ?_, ?_⟩
  · intro v
    obtain ⟨a, ha, hclass⟩ := he (toUpstream v)
    refine ⟨a, ha.trans (increments_agree v).symm, ?_⟩
    exact hclass
  · intro other hother
    apply Equiv.ext
    intro c
    induction c using Quot.ind with
    | mk v =>
      obtain ⟨a, ha, hclass⟩ := hother v
      obtain ⟨b, hb, hupstream⟩ := he (toUpstream v)
      have edgeEq : a = b := Subtype.ext (ha.trans ((increments_agree v).trans hb.symm))
      calc
        other (Quot.mk _ v) = ⟦a⟧ := hclass
        _ = ⟦b⟧ := congrArg Quotient.mk'' edgeEq
        _ = f (Quot.mk _ v) := hupstream.symm
