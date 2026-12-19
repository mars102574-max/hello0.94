import Direct300.Schedule

namespace Direct300.S1343

def slice : Slice := ⟨5033196156, 5036765002, 15621788637, 15633433648, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223053 := by decide +kernel

def plan : Schedule 5033196156 5036765002 15621788637 15633433648 :=
  .leaf slice bounds.1

end Direct300.S1343
