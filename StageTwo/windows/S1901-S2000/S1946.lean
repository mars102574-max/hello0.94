import Direct300.Schedule

namespace Direct300.S1946

def slice : Slice := ⟨7165794119, 7169302530, 22643729323, 22655374331, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219276 := by decide +kernel

def plan : Schedule 7165794119 7169302530 22643729323 22655374331 :=
  .leaf slice bounds.1

end Direct300.S1946
