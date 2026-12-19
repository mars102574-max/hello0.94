import Direct300.Schedule

namespace Direct300.S1205

def slice : Slice := ⟨4539465120, 4543052022, 14014777336, 14026422345, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224182 := by decide +kernel

def plan : Schedule 4539465120 4543052022 14014777336 14026422345 :=
  .leaf slice bounds.1

end Direct300.S1205
