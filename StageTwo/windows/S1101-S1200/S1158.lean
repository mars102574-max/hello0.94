import Direct300.Schedule

namespace Direct300.S1158

def slice : Slice := ⟨4370866637, 4374456180, 13467931327, 13479563297, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224347 := by decide +kernel

def plan : Schedule 4370866637 4374456180 13467931327 13479563297 :=
  .leaf slice bounds.1

end Direct300.S1158
