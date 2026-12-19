import Direct300.Schedule

namespace Direct300.S1204

def slice : Slice := ⟨4535878079, 4539465120, 14003132325, 14014777336, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 224191 := by decide +kernel

def plan : Schedule 4535878079 4539465120 14003132325 14014777336 :=
  .leaf slice bounds.1

end Direct300.S1204
