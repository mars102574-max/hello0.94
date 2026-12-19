import Direct300.Schedule

namespace Direct300.S4586

def slice : Slice := ⟨16226565227, 16229941039, 53386326310, 53397970258, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210989 := by decide +kernel

def plan : Schedule 16226565227 16229941039 53386326310 53397970258 :=
  .leaf slice bounds.1

end Direct300.S4586
