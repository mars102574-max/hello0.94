import Direct300.Schedule

namespace Direct300.S1181

def slice : Slice := ⟨4453389761, 4456976011, 13735466626, 13747098597, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224141 := by decide +kernel

def plan : Schedule 4453389761 4456976011 13735466626 13747098597 :=
  .leaf slice bounds.1

end Direct300.S1181
