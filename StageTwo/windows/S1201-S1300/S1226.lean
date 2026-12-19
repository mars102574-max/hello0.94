import Direct300.Schedule

namespace Direct300.S1226

def slice : Slice := ⟨4614761073, 4618345086, 14259322534, 14270967545, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 224001 := by decide +kernel

def plan : Schedule 4614761073 4618345086 14259322534 14270967545 :=
  .leaf slice bounds.1

end Direct300.S1226
