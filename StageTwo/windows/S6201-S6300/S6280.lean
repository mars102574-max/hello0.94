import Direct300.Schedule

namespace Direct300.S6280

def slice : Slice := ⟨21903959554, 21907289276, 73111176602, 73122820551, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208108 := by decide +kernel

def plan : Schedule 21903959554 21907289276 73111176602 73122820551 :=
  .leaf slice bounds.1

end Direct300.S6280
