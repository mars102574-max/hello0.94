import Direct300.Schedule

namespace Direct300.S1586

def slice : Slice := ⟨5897015695, 5900557189, 18451525930, 18463170937, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221344 := by decide +kernel

def plan : Schedule 5897015695 5900557189 18451525930 18463170937 :=
  .leaf slice bounds.1

end Direct300.S1586
