import Direct300.Schedule

namespace Direct300.S3429

def slice : Slice := ⟨12296455735, 12299875613, 39913278306, 39924923313, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213743 := by decide +kernel

def plan : Schedule 12296455735 12299875613 39913278306 39924923313 :=
  .leaf slice bounds.1

end Direct300.S3429
