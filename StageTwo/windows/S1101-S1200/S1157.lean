import Direct300.Schedule

namespace Direct300.S1157

def slice : Slice := ⟨4367276949, 4370866637, 13456299356, 13467931327, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224356 := by decide +kernel

def plan : Schedule 4367276949 4370866637 13456299356 13467931327 :=
  .leaf slice bounds.1

end Direct300.S1157
