import Direct300.Schedule

namespace Direct300.S8651

def slice : Slice := ⟨29741428196, 29744712205, 100718980642, 100730624593, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205251 := by decide +kernel

def plan : Schedule 29741428196 29744712205 100718980642 100730624593 :=
  .leaf slice bounds.1

end Direct300.S8651
