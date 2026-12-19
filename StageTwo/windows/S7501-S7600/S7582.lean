import Direct300.Schedule

namespace Direct300.S7582

def slice : Slice := ⟨26221069849, 26224372532, 88271598728, 88283242677, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206418 := by decide +kernel

def plan : Schedule 26221069849 26224372532 88271598728 88283242677 :=
  .leaf slice bounds.1

end Direct300.S7582
