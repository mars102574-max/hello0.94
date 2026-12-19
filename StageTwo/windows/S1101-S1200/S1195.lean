import Direct300.Schedule

namespace Direct300.S1195

def slice : Slice := ⟨4503588438, 4507176735, 13898327243, 13909972252, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224269 := by decide +kernel

def plan : Schedule 4503588438 4507176735 13898327243 13909972252 :=
  .leaf slice bounds.1

end Direct300.S1195
