import Direct300.Schedule

namespace Direct300.S1938

def slice : Slice := ⟨7137723859, 7141232931, 22550569247, 22562214259, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219317 := by decide +kernel

def plan : Schedule 7137723859 7141232931 22550569247 22562214259 :=
  .leaf slice bounds.1

end Direct300.S1938
