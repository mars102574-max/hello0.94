import Direct300.Schedule

namespace Direct300.S2709

def slice : Slice := ⟨9821615932, 9825072108, 31528871516, 31540516527, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216011 := by decide +kernel

def plan : Schedule 9821615932 9825072108 31528871516 31540516527 :=
  .leaf slice bounds.1

end Direct300.S2709
