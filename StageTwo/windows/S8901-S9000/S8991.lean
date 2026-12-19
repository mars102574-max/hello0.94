import Direct300.Schedule

namespace Direct300.S8991

def slice : Slice := ⟨30857066134, 30860344723, 104677923444, 104689567391, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204912 := by decide +kernel

def plan : Schedule 30857066134 30860344723 104677923444 104689567391 :=
  .leaf slice bounds.1

end Direct300.S8991
