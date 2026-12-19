import Direct300.Schedule

namespace Direct300.S7512

def slice : Slice := ⟨25989835192, 25993139197, 87456522270, 87468166221, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206501 := by decide +kernel

def plan : Schedule 25989835192 25993139197 87456522270 87468166221 :=
  .leaf slice bounds.1

end Direct300.S7512
