import Direct300.Schedule

namespace Direct300.S8555

def slice : Slice := ⟨29426087293, 29429372873, 99601161501, 99612805449, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205349 := by decide +kernel

def plan : Schedule 29426087293 29429372873 99601161501 99612805449 :=
  .leaf slice bounds.1

end Direct300.S8555
