import Direct300.Schedule

namespace Direct300.S6073

def slice : Slice := ⟨21214205174, 21217539752, 70700879074, 70712523025, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208412 := by decide +kernel

def plan : Schedule 21214205174 21217539752 70700879074 70712523025 :=
  .leaf slice bounds.1

end Direct300.S6073
