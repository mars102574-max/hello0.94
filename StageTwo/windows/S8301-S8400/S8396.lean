import Direct300.Schedule

namespace Direct300.S8396

def slice : Slice := ⟨28903469025, 28906757252, 97749773544, 97761417495, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205515 := by decide +kernel

def plan : Schedule 28903469025 28906757252 97749773544 97761417495 :=
  .leaf slice bounds.1

end Direct300.S8396
