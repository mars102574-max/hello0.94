import Direct300.Schedule

namespace Direct300.S8161

def slice : Slice := ⟨28130264781, 28133557020, 95013445434, 95025089385, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205765 := by decide +kernel

def plan : Schedule 28130264781 28133557020 95013445434 95025089385 :=
  .leaf slice bounds.1

end Direct300.S8161
