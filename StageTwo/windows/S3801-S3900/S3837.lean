import Direct300.Schedule

namespace Direct300.S3837

def slice : Slice := ⟨13688225365, 13691628191, 44664442154, 44676087160, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212677 := by decide +kernel

def plan : Schedule 13688225365 13691628191 44664442154 44676087160 :=
  .leaf slice bounds.1

end Direct300.S3837
