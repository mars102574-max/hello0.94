import Direct300.Schedule

namespace Direct300.S6371

def slice : Slice := ⟨22206870415, 22210198057, 74170775998, 74182419946, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207978 := by decide +kernel

def plan : Schedule 22206870415 22210198057 74170775998 74182419946 :=
  .leaf slice bounds.1

end Direct300.S6371
