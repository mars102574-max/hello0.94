import Direct300.Schedule

namespace Direct300.S8441

def slice : Slice := ⟨29051422607, 29054710080, 98273751266, 98285395219, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205468 := by decide +kernel

def plan : Schedule 29051422607 29054710080 98273751266 98285395219 :=
  .leaf slice bounds.1

end Direct300.S8441
