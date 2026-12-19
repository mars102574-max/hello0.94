import Direct300.Schedule

namespace Direct300.S3584

def slice : Slice := ⟨12826014875, 12829428028, 41718254768, 41729899777, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213323 := by decide +kernel

def plan : Schedule 12826014875 12829428028 41718254768 41729899777 :=
  .leaf slice bounds.1

end Direct300.S3584
