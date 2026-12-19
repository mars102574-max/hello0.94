import Direct300.Schedule

namespace Direct300.S3766

def slice : Slice := ⟨13446523420, 13449929069, 43837646481, 43849291493, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212854 := by decide +kernel

def plan : Schedule 13446523420 13449929069 43837646481 43849291493 :=
  .leaf slice bounds.1

end Direct300.S3766
