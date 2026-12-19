import Direct300.Schedule

namespace Direct300.S7267

def slice : Slice := ⟨25179775649, 25183084385, 84603754665, 84615398616, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206796 := by decide +kernel

def plan : Schedule 25179775649 25183084385 84603754665 84615398616 :=
  .leaf slice bounds.1

end Direct300.S7267
