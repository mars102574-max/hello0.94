import Direct300.Schedule

namespace Direct300.S5953

def slice : Slice := ⟨20813881189, 20817218664, 69303605147, 69315249096, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208593 := by decide +kernel

def plan : Schedule 20813881189 20817218664 69303605147 69315249096 :=
  .leaf slice bounds.1

end Direct300.S5953
