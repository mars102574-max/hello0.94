import Direct300.Schedule

namespace Direct300.S4035

def slice : Slice := ⟨14361231849, 14364627098, 46970154018, 46981799027, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212204 := by decide +kernel

def plan : Schedule 14361231849 14364627098 46970154018 46981799027 :=
  .leaf slice bounds.1

end Direct300.S4035
