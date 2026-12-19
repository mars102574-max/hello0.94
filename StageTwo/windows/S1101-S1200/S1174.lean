import Direct300.Schedule

namespace Direct300.S1174

def slice : Slice := ⟨4428282038, 4431869283, 13654042840, 13665674812, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224203 := by decide +kernel

def plan : Schedule 4428282038 4431869283 13654042840 13665674812 :=
  .leaf slice bounds.1

end Direct300.S1174
