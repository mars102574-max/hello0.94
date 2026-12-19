import Direct300.Schedule

namespace Direct300.S3767

def slice : Slice := ⟨13449929069, 13453334677, 43849291493, 43860936502, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212851 := by decide +kernel

def plan : Schedule 13449929069 13453334677 43849291493 43860936502 :=
  .leaf slice bounds.1

end Direct300.S3767
