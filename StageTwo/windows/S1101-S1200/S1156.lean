import Direct300.Schedule

namespace Direct300.S1156

def slice : Slice := ⟨4363687117, 4367276949, 13444667388, 13456299356, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 224365 := by decide +kernel

def plan : Schedule 4363687117 4367276949 13444667388 13456299356 :=
  .leaf slice bounds.1

end Direct300.S1156
