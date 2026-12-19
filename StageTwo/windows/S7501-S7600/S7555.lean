import Direct300.Schedule

namespace Direct300.S7555

def slice : Slice := ⟨26131890291, 26135193482, 87957212097, 87968856044, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206450 := by decide +kernel

def plan : Schedule 26131890291 26135193482 87957212097 87968856044 :=
  .leaf slice bounds.1

end Direct300.S7555
