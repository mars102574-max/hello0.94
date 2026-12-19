import Direct300.Schedule

namespace Direct300.S9190

def slice : Slice := ⟨31509200316, 31512475835, 106995069374, 107006713321, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204720 := by decide +kernel

def plan : Schedule 31509200316 31512475835 106995069374 107006713321 :=
  .leaf slice bounds.1

end Direct300.S9190
