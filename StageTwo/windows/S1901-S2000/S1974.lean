import Direct300.Schedule

namespace Direct300.S1974

def slice : Slice := ⟨7263998669, 7267504793, 22969789586, 22981434597, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219133 := by decide +kernel

def plan : Schedule 7263998669 7267504793 22969789586 22981434597 :=
  .leaf slice bounds.1

end Direct300.S1974
