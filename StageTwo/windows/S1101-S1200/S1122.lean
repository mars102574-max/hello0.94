import Direct300.Schedule

namespace Direct300.S1122

def slice : Slice := ⟨4241545589, 4245140432, 13049180420, 13060812390, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224678 := by decide +kernel

def plan : Schedule 4241545589 4245140432 13049180420 13060812390 :=
  .leaf slice bounds.1

end Direct300.S1122
