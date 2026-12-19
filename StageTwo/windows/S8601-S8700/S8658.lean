import Direct300.Schedule

namespace Direct300.S8658

def slice : Slice := ⟨29764415914, 29767699809, 100800488288, 100812132239, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205244 := by decide +kernel

def plan : Schedule 29764415914 29767699809 100800488288 100812132239 :=
  .leaf slice bounds.1

end Direct300.S8658
