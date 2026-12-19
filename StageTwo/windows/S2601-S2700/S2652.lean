import Direct300.Schedule

namespace Direct300.S2652

def slice : Slice := ⟨9624518250, 9627977738, 30865105978, 30876750989, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216218 := by decide +kernel

def plan : Schedule 9624518250 9627977738 30865105978 30876750989 :=
  .leaf slice bounds.1

end Direct300.S2652
