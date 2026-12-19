module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting

import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Realization
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Job
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Job
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

public theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
