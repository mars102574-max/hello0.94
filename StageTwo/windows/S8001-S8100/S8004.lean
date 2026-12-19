import Direct300.Schedule

namespace Direct300.S8004

def slice : Slice := ⟨27613166765, 27616461755, 93185345377, 93196989328, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205937 := by decide +kernel

def plan : Schedule 27613166765 27616461755 93185345377 93196989328 :=
  .leaf slice bounds.1

end Direct300.S8004
