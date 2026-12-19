import Direct300.Schedule

namespace Direct300.S1203

def slice : Slice := ⟨4532290899, 4535878079, 13991487316, 14003132325, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224199 := by decide +kernel

def plan : Schedule 4532290899 4535878079 13991487316 14003132325 :=
  .leaf slice bounds.1

end Direct300.S1203
