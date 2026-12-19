import Direct300.Schedule

namespace Direct300.S6510

def slice : Slice := ⟨22669196854, 22672521380, 75789284966, 75800928914, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207783 := by decide +kernel

def plan : Schedule 22669196854 22672521380 75789284966 75800928914 :=
  .leaf slice bounds.1

end Direct300.S6510
