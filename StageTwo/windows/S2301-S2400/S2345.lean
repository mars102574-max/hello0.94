import Direct300.Schedule

namespace Direct300.S2345

def slice : Slice := ⟨8559551882, 8563030654, 27290088084, 27301733095, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217424 := by decide +kernel

def plan : Schedule 8559551882 8563030654 27290088084 27301733095 :=
  .leaf slice bounds.1

end Direct300.S2345
