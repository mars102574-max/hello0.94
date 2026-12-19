import Direct300.Schedule

namespace Direct300.S9017

def slice : Slice := ⟨30942304390, 30945582574, 104980666127, 104992310075, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204887 := by decide +kernel

def plan : Schedule 30942304390 30945582574 104980666127 104992310075 :=
  .leaf slice bounds.1

end Direct300.S9017
