import Direct300.Schedule

namespace Direct300.S1572

def slice : Slice := ⟨5847423932, 5850966874, 18288495797, 18300140806, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221434 := by decide +kernel

def plan : Schedule 5847423932 5850966874 18288495797 18300140806 :=
  .leaf slice bounds.1

end Direct300.S1572
