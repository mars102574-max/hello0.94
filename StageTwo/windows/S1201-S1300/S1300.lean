import Direct300.Schedule

namespace Direct300.S1300

def slice : Slice := ⟨4879617675, 4883191921, 15121053232, 15132698241, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223391 := by decide +kernel

def plan : Schedule 4879617675 4883191921 15121053232 15132698241 :=
  .leaf slice bounds.1

end Direct300.S1300
