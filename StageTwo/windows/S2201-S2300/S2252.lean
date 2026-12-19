import Direct300.Schedule

namespace Direct300.S2252

def slice : Slice := ⟨8235728007, 8239213168, 26207102208, 26218747218, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217823 := by decide +kernel

def plan : Schedule 8235728007 8239213168 26207102208 26218747218 :=
  .leaf slice bounds.1

end Direct300.S2252
