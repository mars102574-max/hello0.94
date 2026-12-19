import Direct300.Schedule

namespace Direct300.S5203

def slice : Slice := ⟨18303564126, 18306921283, 60570643091, 60582287042, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209823 := by decide +kernel

def plan : Schedule 18303564126 18306921283 60570643091 60582287042 :=
  .leaf slice bounds.1

end Direct300.S5203
