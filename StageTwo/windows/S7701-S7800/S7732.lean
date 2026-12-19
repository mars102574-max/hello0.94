import Direct300.Schedule

namespace Direct300.S7732

def slice : Slice := ⟨26716263995, 26719563891, 90018191139, 90029835088, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206244 := by decide +kernel

def plan : Schedule 26716263995 26719563891 90018191139 90029835088 :=
  .leaf slice bounds.1

end Direct300.S7732
