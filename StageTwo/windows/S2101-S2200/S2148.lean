import Direct300.Schedule

namespace Direct300.S2148

def slice : Slice := ⟨7872881178, 7876373833, 24996021227, 25007666236, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218291 := by decide +kernel

def plan : Schedule 7872881178 7876373833 24996021227 25007666236 :=
  .leaf slice bounds.1

end Direct300.S2148
