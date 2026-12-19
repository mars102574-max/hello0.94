import Direct300.Schedule

namespace Direct300.S9284

def slice : Slice := ⟨31817032779, 31820306873, 108089600618, 108101244565, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204631 := by decide +kernel

def plan : Schedule 31817032779 31820306873 108089600618 108101244565 :=
  .leaf slice bounds.1

end Direct300.S9284
