import Direct300.Schedule

namespace Direct300.S1280

def slice : Slice := ⟨4808105753, 4811682577, 14888153044, 14899798052, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223552 := by decide +kernel

def plan : Schedule 4808105753 4811682577 14888153044 14899798052 :=
  .leaf slice bounds.1

end Direct300.S1280
