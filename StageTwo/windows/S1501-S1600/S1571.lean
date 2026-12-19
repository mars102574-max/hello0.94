import Direct300.Schedule

namespace Direct300.S1571

def slice : Slice := ⟨5843880886, 5847423932, 18276850787, 18288495797, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221441 := by decide +kernel

def plan : Schedule 5843880886 5847423932 18276850787 18288495797 :=
  .leaf slice bounds.1

end Direct300.S1571
