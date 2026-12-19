import Direct300.Schedule

namespace Direct300.S1986

def slice : Slice := ⟨7306066813, 7309571966, 23109529701, 23121174708, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219073 := by decide +kernel

def plan : Schedule 7306066813 7309571966 23109529701 23121174708 :=
  .leaf slice bounds.1

end Direct300.S1986
