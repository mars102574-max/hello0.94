import Direct300.Schedule

namespace Direct300.S8391

def slice : Slice := ⟨28887027640, 28890315951, 97691553798, 97703197749, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205520 := by decide +kernel

def plan : Schedule 28887027640 28890315951 97691553798 97703197749 :=
  .leaf slice bounds.1

end Direct300.S8391
