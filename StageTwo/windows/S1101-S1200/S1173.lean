import Direct300.Schedule

namespace Direct300.S1173

def slice : Slice := ⟨4424694651, 4428282038, 13642410871, 13654042840, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224212 := by decide +kernel

def plan : Schedule 4424694651 4428282038 13642410871 13654042840 :=
  .leaf slice bounds.1

end Direct300.S1173
