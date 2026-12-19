import Direct300.Schedule

namespace Direct300.S4897

def slice : Slice := ⟨17274917952, 17278284042, 57007594573, 57019238524, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210381 := by decide +kernel

def plan : Schedule 17274917952 17278284042 57007594573 57019238524 :=
  .leaf slice bounds.1

end Direct300.S4897
