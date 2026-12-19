import Direct300.Schedule

namespace Direct300.S1287

def slice : Slice := ⟨4833140799, 4836716716, 14969668109, 14981313118, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223495 := by decide +kernel

def plan : Schedule 4833140799 4836716716 14969668109 14981313118 :=
  .leaf slice bounds.1

end Direct300.S1287
